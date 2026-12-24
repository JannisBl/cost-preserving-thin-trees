module

public import ThinTrees.Order

@[expose] public section

/-!
# Threshold rounding of fractional deletions

Keep exactly the edges whose deleted fraction is below the threshold.
Each discarded edge has already paid at least the threshold fraction of
its prize. Each kept edge has at least the complementary fraction left
in every cut containing it.
-/

open scoped BigOperators

namespace ThinTrees

/-- Round fractional deletions while bounding both the lost prize and the
load on every cut for the same set of retained edges. -/
theorem threshold_delete {m : ℕ} (R : Finset (Fin m))
    (p d : EdgeVec m) (hp : ∀ e, 0 ≤ p e) (hd : ∀ e, 0 ≤ d e)
    (hdR : ∀ e, d e ≤ incidence R e) (ε : ℝ) :
    ∃ J : Finset (Fin m), J ⊆ R ∧
      ε * (cost p (incidence R) - cost p (incidence J)) ≤ cost p d ∧
      ∀ D : Finset (Fin m), (1 - ε) * (∑ i ∈ D, incidence J i) ≤
        (∑ i ∈ D, incidence R i) - ∑ i ∈ D, d i := by
  classical
  let J := R.filter (fun i => d i < ε)
  have bounds (i : Fin m) :
      ε * (incidence R i - incidence J i) ≤ d i ∧
      (1 - ε) * incidence J i ≤ incidence R i - d i := by
    by_cases hiJ : i ∈ J
    · obtain ⟨hiR, hsmall⟩ := Finset.mem_filter.mp hiJ
      have hr : incidence R i = 1 := by simp [incidence, hiR]
      have hj : incidence J i = 1 := by simp [incidence, hiJ]
      rw [hr, hj, sub_self, mul_zero, mul_one]
      exact ⟨hd i, sub_le_sub_left hsmall.le 1⟩
    · have hj : incidence J i = 0 := by simp [incidence, hiJ]
      rw [hj, sub_zero, mul_zero]
      refine ⟨?_, sub_nonneg.mpr (hdR i)⟩
      by_cases hiR : i ∈ R
      · have hlarge : ε ≤ d i :=
          not_lt.mp (fun h => hiJ (Finset.mem_filter.mpr ⟨hiR, h⟩))
        simpa [incidence, hiR] using hlarge
      · simpa [incidence, hiR] using hd i
  refine ⟨J, Finset.filter_subset _ _, ?_, ?_⟩
  · unfold cost
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro i _
    rw [← mul_sub, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (bounds i).1 (hp i)
  · intro s
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum (fun i _ => (bounds i).2)

end ThinTrees
