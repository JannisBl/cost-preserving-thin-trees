module

public import ThinTrees.MarkedBall

@[expose] public section

/-! # One residue class of scales and the rejection rule -/

noncomputable section
namespace ThinTrees.Marked.Instance.Groups

variable {I F V : Type} [Fintype I] [DecidableEq I] [DecidableEq F] {M : Instance I F V}
  {G : Groups M} {n : ℕ} {S : Finset I}

def β (n : ℕ) : ℝ := width n / 4

theorem β_pos (n : ℕ) : 0 < β n := div_pos (width_pos _) (by norm_num)

/-- The three properties shared by a class with one h, flag, and residue. -/
structure Batch (G : Groups M) (n : ℕ) (S : Finset I) where
  u : I → ℝ
  sub : S ⊆ G.keep
  win : ∀ i ∈ S, G.Window i (u i) n
  flag : ∀ i ∈ S, ∀ j ∈ S, n = G.level i → n = G.level j
  gap : ∀ i ∈ S, ∀ j ∈ S, M.r j < M.r i →
    140 * M.r j ≤ β n * M.r i ∧ 50 * M.r j ≤ M.r i ∧ (2:ℝ)^(n+1) * M.r j ≤ M.r i

namespace Batch

variable (B : Batch G n S)

def radius (i : I) := B.u i + width n * M.r i / 2
def buffer (i : I) := B.radius i + β n * M.r i

theorem buffer_le (h : M.Geometry) {i : I} (hi : i ∈ S) : B.buffer i ≤ 8 * M.r i := by
  unfold buffer radius β
  linarith only [(B.win i hi).hi, mul_pos (width_pos n) (h.r_pos i)]

theorem radius_le (h : M.Geometry) {i : I} (hi : i ∈ S) : B.radius i ≤ 8 * M.r i := by
  have hh := B.buffer_le h hi
  unfold buffer at hh
  linarith only [hh, mul_pos (β_pos n) (h.r_pos i)]

def reject (i j : I) : Prop :=
  M.r j < M.r i ∧ M.d (M.x i) (M.x j) ≤ B.buffer i ∧ 64 * M.r i ≤ G.R j

instance (i j : I) : Decidable (B.reject i j) := by unfold reject; infer_instance

theorem rejected_counted (h : M.Geometry) {i j : I} (hi : i ∈ S) (hj : j ∈ S)
    (hr : B.reject i j) :
    j ∈ G.counted i (B.u i + width n * M.r i) := by
  obtain ⟨hl, hd, hR⟩ := hr
  have hg := (B.gap i hi j hj hl).1
  unfold buffer radius β at hd
  unfold β at hg
  refine Finset.mem_filter.mpr ⟨B.sub hj, hl.le, hR, ?_, ?_⟩
  · linarith only [hd, mul_pos (width_pos n) (h.r_pos i)]
  · linarith only [hd, hg, h.tri (M.x i) (M.x j) (M.y j), h.short j, h.r_pos j]

/-- At the cap, no smaller member of the same class can be rejected. Otherwise
the stopping test gives fewer than 2^(h+1) rejections, each small enough. -/
theorem rejected_total (h : M.Geometry) {i : I} (hi : i ∈ S)
    {U : Finset I} (hU : U ⊆ S) (hr : ∀ j ∈ U, B.reject i j) :
    ∑ j ∈ U, M.r j ≤ M.r i := by
  rcases (B.win i hi).upper.eq_or_lt with he | hl
  · have hem : U = ∅ := by
      by_contra! hn
      obtain ⟨j, hj⟩ := hn
      have hR := (G.level_eq h (B.sub (hU hj))).1
      rw [← B.flag i hi j (hU hj) he] at hR
      have hg := (B.gap i hi j (hU hj) (hr j hj).1).2.2
      rw [pow_succ] at hg
      linarith only [hg, hR, (hr j hj).2.2, h.r_pos i]
    rw [hem, Finset.sum_empty]; exact (h.r_pos i).le
  have hsub : U ⊆ G.counted i (B.u i + width n * M.r i) :=
    fun j hj => B.rejected_counted h hi (hU hj) (hr j hj)
  have hc : (U.card:ℝ) ≤ 2^(n+1) := by
    exact_mod_cast (Finset.card_le_card hsub).trans ((B.win i hi).stop hl).le
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < 2^(n+1) by positivity)).mp
  rw [Finset.mul_sum]
  have hsum := Finset.sum_le_card_nsmul U (fun j => (2:ℝ)^(n+1) * M.r j) (M.r i)
    (fun j hj => (B.gap i hi j (hU hj) (hr j hj).1).2.2)
  rw [nsmul_eq_mul] at hsum
  exact hsum.trans (mul_le_mul_of_nonneg_right hc (h.r_pos i).le)

def Chosen (T : Finset I) : Prop :=
  T ⊆ S ∧ ∀ i ∈ T, ∀ j ∈ T, ¬ B.reject i j

/-- Greedily take a largest remaining radius, charging rejections to that radius. -/
theorem select (h : M.Geometry) :
    ∃ T, B.Chosen T ∧ ∑ j ∈ S, M.r j ≤ 2 * ∑ i ∈ T, M.r i := by
  suffices ∀ U ⊆ S, ∃ T ⊆ U, B.Chosen T ∧ ∑ j ∈ U, M.r j ≤ 2 * ∑ i ∈ T, M.r i by
    obtain ⟨T, _, ht⟩ := this S (Finset.Subset.refl _)
    exact ⟨T, ht⟩
  intro U hU
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl | hn
    · exact ⟨∅, Finset.Subset.refl _, ⟨Finset.empty_subset _, by simp⟩, by simp⟩
    obtain ⟨i, hi, hmax⟩ := U.exists_max_image M.r hn
    let V' := (U.erase i).filter fun j => ¬ B.reject i j
    have he : V' ⊆ U.erase i := Finset.filter_subset _ _
    have hs : V' ⊂ U := Finset.ssubset_of_subset_of_ssubset he (Finset.erase_ssubset hi)
    obtain ⟨T, ht, ⟨hsub, hsel⟩, hcharge⟩ := ih V' hs (hs.1.trans hU)
    have hnot : i ∉ T := fun hi' => Finset.notMem_erase i U (he (ht hi'))
    refine ⟨insert i T, Finset.insert_subset hi (ht.trans hs.1),
      ⟨Finset.insert_subset (hU hi) hsub, ?_⟩, ?_⟩
    · intro a ha b hb
      rcases Finset.mem_insert.mp ha with rfl | haT
      · rcases Finset.mem_insert.mp hb with rfl | hb
        · exact fun hr => (lt_irrefl _) hr.1
        · exact (Finset.mem_filter.mp (ht hb)).2
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact fun hr => hr.1.not_ge (hmax a (hs.1 (ht haT)))
      exact hsel a haT b hb
    · have hrej := B.rejected_total h (hU hi)
        (U := (U.erase i).filter (B.reject i))
        ((Finset.filter_subset _ _).trans ((Finset.erase_subset i U).trans hU))
        (fun _ hj => (Finset.mem_filter.mp hj).2)
      have heq := Finset.sum_filter_add_sum_filter_not (U.erase i) (B.reject i) M.r
      rw [Finset.sum_insert hnot]
      unfold V' at hcharge
      linarith only [hrej, heq, hcharge, U.sum_erase_add M.r hi]

end Batch
end ThinTrees.Marked.Instance.Groups
