module

public import Mathlib

@[expose] public section

noncomputable section
namespace ThinTrees

open Matrix
variable {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}

/- The Frobenius perturbation estimate written as two finite sums. -/
theorem perturbed_form {ρ : ℝ} (hρ : 0 ≤ ρ) (h : ∀ i j, |A i j| ≤ ρ) (v : ι → ℝ) :
    |v ⬝ᵥ A *ᵥ v| ≤ ρ * Fintype.card ι * (v ⬝ᵥ v) := by
  have hs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1 : ℝ)) (fun i => |v i|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, sq_abs] at hs
  calc
    _ ≤ ∑ i, ∑ j, ρ * |v i| * |v j| := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro i _
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, abs_mul, ← mul_assoc, mul_comm |v i|]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (h i j) (abs_nonneg _)) (abs_nonneg _)
    _ = ρ * (∑ i, |v i|)^2 := by simp only [← Finset.mul_sum, ← Finset.sum_mul]; ring
    _ ≤ _ := by
      rw [mul_assoc, dotProduct]
      simp only [← sq]
      exact mul_le_mul_of_nonneg_left hs hρ

end ThinTrees
