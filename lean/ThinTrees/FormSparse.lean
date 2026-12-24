module

public import ThinTrees.FormTour

@[expose] public section

/-! # Greedy removal of crowded balls and coloring of the remaining centers -/

noncomputable section
namespace ThinTrees.Form.Tour
open Finset
open scoped Classical
variable {V : Type} {d : V → V → ℝ} {u r : ℝ} {N : ℕ}
variable {B X : Finset V}

def Separated (d : V → V → ℝ) (r : ℝ) (B : Finset V) :=
  ∀ x ∈ B, ∀ y ∈ B, x ≠ y → r < d x y

def nearby (d : V → V → ℝ) (r : ℝ) (B : Finset V) (v : V) :=
  B.filter (fun x => d x v ≤ 1000*r)

def Sparse (d : V → V → ℝ) (r : ℝ) (N : ℕ) (B : Finset V) :=
  ∀ v : V, (nearby d r B v).card < N

theorem maximal (hd : Metric d) (X : Finset V) (hr : 0 ≤ r) :
    ∃ B ⊆ X, Separated d r B ∧ ∀ x ∈ X, ∃ y ∈ B, d x y ≤ r := by
  let A := X.powerset.filter (Separated d r)
  have he : ∅ ∈ A := by simp [A,Separated]
  obtain ⟨B,hb,hm⟩ := exists_max_image A Finset.card ⟨_,he⟩
  obtain ⟨hsub,hsep⟩ := mem_filter.mp hb
  have hs := mem_powerset.mp hsub
  refine ⟨B,hs,hsep,fun x hx => ?_⟩
  by_contra! h
  have hnot : x ∉ B := fun h' => (h x h').not_ge (by rw [hd.diag]; exact hr)
  have hi : insert x B ∈ A := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx hs),?_⟩
    intro a ha b hb' hne
    rcases mem_insert.mp ha with rfl|ham
    · rcases mem_insert.mp hb' with rfl|hb'
      · exact False.elim (hne rfl)
      · exact h _ hb'
    rcases mem_insert.mp hb' with rfl|hb'
    · rw [hd.symm]; exact h _ ham
    · exact hsep a ham b hb' hne
  have hh := hm _ hi
  rw [card_insert_of_notMem hnot] at hh
  omega

/-- The recursive removal on a single dyadic scale. -/
structure Split (d : V → V → ℝ) (u r : ℝ) (N : ℕ) (B : Finset V)
    (S : Finset (Cluster V)) (X : Finset V) : Prop where
  sub : X ⊆ B
  sparse : Sparse d r N X
  clusters : ∀ c ∈ S, c.r = r ∧ c.points ⊆ B ∧ Good d (separation u) c
  disjoint : ∀ c ∈ S, ∀ b ∈ S, c ≠ b → Disjoint c.points b.points
  account : (B.card : ℝ) * r = (∑ c ∈ S, (c.points.card : ℝ) * c.r) + (X.card : ℝ)*r

theorem remove (hu : 1 ≤ u) (hr : 0 < r) (hN : (N:ℝ) = 640000000 * u)
    (hsep : Separated d (separation u * r) B)
    (hfar : ∀ x ∈ B, ∃ y, separation u * r / 10 < d x y) :
    ∃ S X, Split d u r N B S X := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    by_cases h : Sparse d r N B
    · exact ⟨∅,B,Subset.rfl,h,by simp,by simp,by simp⟩
    unfold Sparse at h
    push Not at h
    obtain ⟨v,hv⟩ := h
    let C := nearby d r B v
    have hc : C ⊆ B := filter_subset _ _
    have hu' : 0 < u := by linarith
    have hpos : 0 < (N:ℝ) := by rw [hN]; positivity
    have hne : C.Nonempty := card_pos.mp ((Nat.cast_pos.mp hpos).trans_le hv)
    have htt := sdiff_ssubset hc hne
    obtain ⟨S,X,hS⟩ := ih _ htt
      (fun x hx y hy => hsep x (htt.1 hx) y (htt.1 hy))
      (fun x hx => hfar x (htt.1 hx))
    let c : Cluster V := ⟨r,v,C⟩
    have hg : Good d (separation u) c := by
      refine ⟨hr,?_,fun x hx => (mem_filter.mp hx).2,fun x hx => hfar x (hc hx),
        fun x hx y hy => hsep x (hc hx) y (hc hy)⟩
      change 2002*r ≤ (C.card : ℝ) * (separation u * r / 10) / 2
      have hn : (N:ℝ) ≤ C.card := by exact_mod_cast hv
      refine le_trans ?_ (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hn (by have := sep_pos hu; positivity)) (by norm_num))
      rw [hN,separation]
      field_simp
      linarith
    have hd (b : Cluster V) (hb : b ∈ S) : Disjoint c.points b.points :=
      disjoint_left.mpr fun _ he he' => (mem_sdiff.mp ((hS.clusters b hb).2.1 he')).2 he
    have hnot : c ∉ S := fun h => hne.ne_empty (disjoint_self.mp (hd c h))
    refine ⟨insert c S,X,hS.sub.trans htt.1,hS.sparse,?_,?_,?_⟩
    · intro b hb
      rcases mem_insert.mp hb with rfl|hb
      · exact ⟨rfl,hc,hg⟩
      · obtain ⟨hr',hs,hg'⟩ := hS.clusters b hb
        exact ⟨hr',hs.trans htt.1,hg'⟩
    · intro b hb b' hb' hne'
      rcases mem_insert.mp hb with rfl|hb <;> rcases mem_insert.mp hb' with rfl|hb'
      · exact False.elim (hne' rfl)
      · exact hd _ hb'
      · exact (hd _ hb).symm
      · exact hS.disjoint _ hb _ hb' hne'
    · rw [sum_insert hnot]
      have ha : ((B \ C).card : ℝ) + C.card = B.card := by
        exact_mod_cast card_sdiff_add_card_eq_card hc
      change _ = (C.card : ℝ)*r + _ + _
      linarith only [hS.account,congrArg (fun z : ℝ => z*r) ha]

theorem color (hd : Metric d) (hr : 0 < r) (hn : 0 < N) (h : Sparse d r N X) :
    ∃ f : V → Fin N, ∀ i, Separated d (900*r) (X.filter (fun x => f x = i)) := by
  induction X using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0,hn⟩,by simp [Separated]⟩
  | @insert x X hx ih =>
    have hsmall : Sparse d r N X := fun v => lt_of_le_of_lt
      (card_le_card (filter_subset_filter _ (subset_insert x X))) (h v)
    obtain ⟨f,hf⟩ := ih hsmall
    have hh : ((nearby d r X x).image f).card < (univ : Finset (Fin N)).card := by
      rw [card_univ,Fintype.card_fin]
      exact card_image_le.trans_lt (hsmall x)
    obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card hh
    have hfar (y : V) (hy : y ∈ X) (he : f y = i) : 900*r < d y x := by
      by_contra! hle
      exact hi (mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,by linarith⟩,he⟩)
    refine ⟨Function.update f x i,fun j a ha b hb hab => ?_⟩
    obtain ⟨ha,ha'⟩ := mem_filter.mp ha
    obtain ⟨hb,hb'⟩ := mem_filter.mp hb
    have he (a : V) (ha : a ∈ X) : Function.update f x i a = f a :=
      Function.update_of_ne (show a ≠ x from fun h' => hx (h' ▸ ha)) _ _
    rcases mem_insert.mp ha with rfl|ham <;> rcases mem_insert.mp hb with rfl|hb
    · exact False.elim (hab rfl)
    · rw [Function.update_self] at ha'
      rw [he _ hb] at hb'
      rw [hd.symm]
      exact hfar _ hb (hb'.trans ha'.symm)
    · rw [Function.update_self] at hb'
      rw [he _ ham] at ha'
      exact hfar _ ham (ha'.trans hb'.symm)
    · exact hf j _ (mem_filter.mpr ⟨ham,(he _ ham).symm.trans ha'⟩)
        _ (mem_filter.mpr ⟨hb,(he _ hb).symm.trans hb'⟩) hab

end ThinTrees.Form.Tour
