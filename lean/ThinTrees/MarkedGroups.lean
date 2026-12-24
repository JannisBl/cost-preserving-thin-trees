module

public import ThinTrees.MarkedData

@[expose] public section

/-! # Distances to a majority and the groups in Section 2.5 -/

noncomputable section
namespace ThinTrees.Marked.Instance

variable {I F V : Type} [Fintype I] [DecidableEq I] [DecidableEq F] {M : Instance I F V}

structure Top (M : Instance I F V) where
  top : F → Finset I
  sub (f : F) : top f ⊆ M.fiber f
  card (f : F) : (top f).card = (M.fiber f).card / 2
  largest (f : F) (i : I) : i ∈ top f → ∀ j ∈ M.fiber f \ top f, M.r j ≤ M.r i

/-- Fix the order of the fiber, then sort by descending mark radius.
At a dyadic input this compares just the integer exponents. -/
def orderedTop (M : Instance I F V) : Top M where
  top f := (((M.fiber f).toList.insertionSort (fun i j => M.r j ≤ M.r i)).take
    ((M.fiber f).card/2)).toFinset
  sub f := by
    intro i hi
    exact Finset.mem_toList.mp ((List.mem_insertionSort (fun i j => M.r j ≤ M.r i)).mp
      (List.mem_of_mem_take (List.mem_toFinset.mp hi)))
  card f := by
    have hd := (List.perm_insertionSort (fun i j => M.r j ≤ M.r i)
      (M.fiber f).toList).nodup_iff.mpr (Finset.nodup_toList _)
    rw [List.toFinset_card_of_nodup (hd.sublist (List.take_sublist _ _)),
      List.length_take,List.length_insertionSort,Finset.length_toList,
      min_eq_left (Nat.div_le_self _ _)]
  largest f i hi j hj := by
    let r := fun i j => M.r j ≤ M.r i
    let l := List.insertionSort r (M.fiber f).toList
    let : Std.Total r := ⟨fun _ _ => le_total _ _⟩
    let : IsTrans I r := ⟨fun _ _ _ h₁ h₂ => h₂.trans h₁⟩
    have hp : List.Pairwise r l := List.pairwise_insertionSort _ _
    rw [← List.take_append_drop ((M.fiber f).card/2) l,List.pairwise_append] at hp
    obtain ⟨hj,hnot⟩ := Finset.mem_sdiff.mp hj
    have hj' : j ∈ l := (List.mem_insertionSort r).mpr (Finset.mem_toList.mpr hj)
    rw [← List.take_append_drop ((M.fiber f).card/2) l,List.mem_append] at hj'
    exact hp.2.2 i (List.mem_toFinset.mp hi) j
      (hj'.resolve_left (fun h => hnot (List.mem_toFinset.mpr h)))

theorem exists_top (M : Instance I F V) : Nonempty (Top M) := ⟨orderedTop M⟩

def Top.bot (T : Top M) (f : F) : Finset I := M.fiber f \ T.top f

theorem Top.sizes (T : Top M) (f : F) :
    (T.top f).card ≤ (T.bot f).card ∧ (T.bot f).card ≤ (T.top f).card + 1 := by
  unfold bot
  rw [Finset.card_sdiff_of_subset (T.sub f), T.card]
  omega

omit [DecidableEq I] in
theorem le_maximum {f : F} {i : I} (hi : i ∈ M.fiber f) : M.r i ≤ M.maximum f := by
  rw [maximum, dite_eq_left (show (M.fiber f).Nonempty from ⟨i, hi⟩)]
  exact Finset.le_sup' _ hi

omit [DecidableEq I] in
theorem Geometry.maximum_nn (h : M.Geometry) (f : F) : 0 ≤ M.maximum f := by
  rcases (M.fiber f).eq_empty_or_nonempty with he | ⟨i, hi⟩
  · simp [maximum, he]
  exact (h.r_pos i).le.trans (le_maximum hi)

theorem Top.total (T : Top M) (h : M.Geometry) (f : F) :
    ∑ i ∈ M.fiber f, M.r i ≤ 2 * (∑ i ∈ T.top f, M.r i) + M.maximum f := by
  have hs := Finset.sum_sdiff (f := M.r) (T.sub f)
  change (∑ i ∈ T.bot f, M.r i) + _ = _ at hs
  have hc : ((T.bot f).card : ℝ) ≤ (T.top f).card + 1 := by exact_mod_cast (T.sizes f).2
  rcases (T.top f).eq_empty_or_nonempty with he | hn
  · have hh := Finset.sum_le_card_nsmul (T.bot f) M.r (M.maximum f)
      (fun _ hi => le_maximum (Finset.mem_sdiff.mp hi).1)
    rw [nsmul_eq_mul] at hh
    simp only [he, Finset.sum_empty, Finset.card_empty, Nat.cast_zero] at hs hc ⊢
    linarith only [hs, hh, mul_le_mul_of_nonneg_right hc (h.maximum_nn f)]
  obtain ⟨i, hi, hmin⟩ := (T.top f).exists_min_image M.r hn
  have hb := Finset.sum_le_card_nsmul (T.bot f) M.r (M.r i) (T.largest f i hi)
  have ht := Finset.card_nsmul_le_sum (T.top f) M.r (M.r i) hmin
  rw [nsmul_eq_mul] at hb ht
  linarith only [hs, hb, ht, mul_le_mul_of_nonneg_right hc (h.r_pos i).le, le_maximum (T.sub f hi)]

/-- Strict majority inside R, and at least half strictly outside R/2 when R is positive. -/
def Median (B : Finset I) (d : I → ℝ) (R : ℝ) : Prop :=
  B.card < 2 * (B.filter fun j => d j ≤ R).card ∧
    (R = 0 ∨ ((∃ k : ℤ, R = 2^k) ∧ B.card ≤ 2 * (B.filter fun j => R/2 < d j).card))

/-- Smallest attained distance containing a strict majority, rounded
up to the next dyadic value. Empty color classes get radius zero. -/
def majorityRadius (B : Finset I) (d : I → ℝ) :=
  let good := B.filter fun i => B.card < 2 * (B.filter fun j => d j ≤ d i).card
  if h : good.Nonempty then
    let r := (good.image d).min' (h.image d)
    if r = 0 then 0 else (2:ℝ)^Int.clog 2 r
  else 0

omit [Fintype I] [DecidableEq I] in
theorem majority_spec (B : Finset I) (d : I → ℝ) (hn : B.Nonempty)
    (hd : ∀ j, 0 ≤ d j) : Median B d (majorityRadius B d) := by
  let count := fun r => (B.filter fun j => d j ≤ r).card
  let good := B.filter fun i => B.card < 2 * count (d i)
  have hh : good.Nonempty := by
    obtain ⟨i, hi, hmax⟩ := B.exists_max_image d hn
    refine ⟨i, Finset.mem_filter.mpr ⟨hi, ?_⟩⟩
    have hc : count (d i) = B.card := by unfold count; rw [Finset.filter_true_of_mem hmax]
    rw [hc]
    have := Finset.card_pos.mpr hn
    omega
  obtain ⟨i,hi,he⟩ := Finset.mem_image.mp (Finset.min'_mem (good.image d) (hh.image d))
  have hmin (j) (hj : j ∈ good) : d i ≤ d j := he.trans_le
    (Finset.min'_le _ _ (Finset.mem_image_of_mem d hj))
  have hmaj := (Finset.mem_filter.mp hi).2
  rw [majorityRadius]
  dsimp only
  rw [dite_eq_left hh,← he]
  rcases (hd i).eq_or_lt with hz | hp
  · rw [ite_eq_left hz.symm,← hz.symm]
    exact ⟨hmaj,.inl hz.symm⟩
  rw [ite_eq_right hp.ne']
  let k := Int.clog 2 (d i)
  let R := (2:ℝ)^k
  have hk' : d i ≤ R := by simpa [R,k] using Int.self_le_zpow_clog (by decide : 1 < 2) (d i)
  have hhalf : R / 2 < d i := by
    simpa [R,k,zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0)] using
      Int.zpow_pred_clog_lt_self (by decide : 1 < 2) hp
  have hsub : B.filter (fun j => d j ≤ d i) ⊆ B.filter (fun j => d j ≤ R) :=
    Finset.monotone_filter_right _ (fun _ _ hj => hj.trans hk')
  refine ⟨hmaj.trans_le (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)),
    .inr ⟨⟨k, rfl⟩, ?_⟩⟩
  let low := B.filter fun j => ¬ R/2 < d j
  have hlow : 2 * low.card ≤ B.card := by
    by_contra! hgt
    have hne : low.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j, hj, hmax⟩ := low.exists_max_image d hne
    have hs : low ⊆ B.filter (fun k => d k ≤ d j) :=
      fun k h => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, hmax k h⟩
    obtain ⟨hb, hle⟩ := Finset.mem_filter.mp hj
    have hg : j ∈ good := Finset.mem_filter.mpr
      ⟨hb, hgt.trans_le (Nat.mul_le_mul_left 2 (Finset.card_le_card hs))⟩
    exact hle (hhalf.trans_le (hmin j hg))
  have hsum : (B.filter fun j => R / 2 < d j).card + low.card = B.card :=
    Finset.card_filter_add_card_filter_not _
  change B.card ≤ 2 * (B.filter fun j => R / 2 < d j).card
  omega

omit [Fintype I] [DecidableEq I] in
theorem exists_median (B : Finset I) (d : I → ℝ) (hn : B.Nonempty)
    (hd : ∀ j, 0 ≤ d j) : ∃ R, Median B d R :=
  ⟨_,majority_spec B d hn hd⟩

structure Groups (M : Instance I F V) extends Top M where
  R : I → ℝ
  median (f : F) (i : I) : i ∈ top f → Median (toTop.bot f) (fun j => M.d (M.x i) (M.x j)) (R i)

def Geometry.sortedGroups (h : M.Geometry) : Groups M where
  toTop := orderedTop M
  R i := majorityRadius ((orderedTop M).bot (M.color i)) (fun j => M.d (M.x i) (M.x j))
  median f i hi := by
    have he := (Finset.mem_filter.mp ((orderedTop M).sub f hi)).2
    have hn := (Finset.card_pos.mpr ⟨i,hi⟩).trans_le ((orderedTop M).sizes f).1
    rw [he]
    exact majority_spec _ _ (Finset.card_pos.mp hn) (fun _ => h.nonneg _ _)

theorem Geometry.groups (h : M.Geometry) : Nonempty (Groups M) := ⟨h.sortedGroups⟩

namespace Groups

theorem close (G : Groups M) (h : M.Geometry) {f : F} {i j : I}
    (hi : i ∈ G.top f) (hj : j ∈ G.top f) : M.d (M.x i) (M.x j) ≤ G.R i + G.R j := by
  let B := G.bot f
  let L := B.filter fun k => M.d (M.x i) (M.x k) ≤ G.R i
  let R := B.filter fun k => M.d (M.x j) (M.x k) ≤ G.R j
  have hl : B.card < 2 * L.card := (G.median f i hi).1
  have hr : B.card < 2 * R.card := (G.median f j hj).1
  have hs : L ∪ R ⊆ B := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hc := Finset.card_le_card hs
  have hd := Finset.card_union_add_card_inter L R
  obtain ⟨k, hk⟩ := Finset.card_pos.mp (show 0 < (L ∩ R).card by omega)
  obtain ⟨h₁, h₂⟩ := Finset.mem_inter.mp hk
  exact (h.tri _ (M.x k) _).trans (add_le_add (Finset.mem_filter.mp h₁).2
    ((h.symm _ _).le.trans (Finset.mem_filter.mp h₂).2))

def big (G : Groups M) (f : F) := (G.top f).filter fun i => 128 * M.r i < G.R i

def radii (G : Groups M) (f : F) := (G.big f).image G.R

def group (G : Groups M) (f : F) (R : ℝ) := (G.big f).filter fun i => G.R i = R

end Groups
end ThinTrees.Marked.Instance
