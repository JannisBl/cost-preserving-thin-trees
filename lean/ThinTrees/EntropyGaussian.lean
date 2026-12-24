module

public import Mathlib

@[expose] public section

/-!
# Correlation matrices for complete sign assignments

Realize the kernel of Section 3 as the expected Gram matrix of random
planar unit vectors. The two coordinates are the cosine and sine of a
Gaussian linear functional.
-/

noncomputable section
namespace ThinTrees
open Matrix MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι]

private theorem gaussian_cos_integral (u : E) :
    ∫ ξ, Real.cos ⟪ξ, u⟫ ∂(stdGaussian E) = Real.exp (- ‖u‖ ^ 2 / 2) := by
  have hint : Integrable (fun ξ : E => Complex.exp (⟪ξ, u⟫ * Complex.I))
      (stdGaussian E) :=
    Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun ξ => by simp)
  have h := integral_re hint
  simp only [RCLike.re_to_complex, ← charFun_apply, charFun_stdGaussian] at h
  convert h using 1
  · apply integral_congr_ae
    exact Filter.Eventually.of_forall fun ξ => by simp [Complex.exp_re]
  · rw [← Complex.exp_ofReal_re]
    push_cast
    rfl

private theorem expected_gram_posSemidef (u : ι → E) :
    (Matrix.of fun i j => Real.exp (- ‖u i - u j‖ ^ 2 / 2)).PosSemidef := by
  let g := fun (ξ : E) (i j : ι) => Real.cos ⟪ξ, u i - u j⟫
  have hgram (ξ : E) : (Matrix.of (g ξ)).PosSemidef := by
    let c := fun i => Real.cos ⟪ξ, u i⟫
    let s := fun i => Real.sin ⟪ξ, u i⟫
    have heq : Matrix.of (g ξ) = Matrix.vecMulVec c (star c) + Matrix.vecMulVec s (star s) := by
      ext i j
      simp [g, c, s, inner_sub_right, Real.cos_sub, Matrix.vecMulVec]
    rw [heq]
    exact (Matrix.posSemidef_vecMulVec_self_star c).add
      (Matrix.posSemidef_vecMulVec_self_star s)
  have hgy (i j : ι) : Integrable (fun ξ => g ξ i j) (stdGaussian E) := by
    unfold g
    refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, norm_sub_rev]
  have h := integral_nonneg (μ := stdGaussian E)
    (f := fun ξ => star x ⬝ᵥ (Matrix.of (g ξ)) *ᵥ x)
    (fun ξ => (hgram ξ).dotProduct_mulVec_nonneg x)
  have hi (i : ι) : Integrable (fun ξ => ∑ j, g ξ i j * x j) (stdGaussian E) :=
    integrable_finsetSum _ (fun j _ => (hgy i j).mul_const _)
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply] at h ⊢
  rw [integral_finsetSum _ (fun i _ => (hi i).const_mul _)] at h
  simp_rw [integral_const_mul, integral_finsetSum _ (fun j _ => (hgy _ j).mul_const _),
    integral_mul_const, show ∀ i j, (∫ ξ, g ξ i j ∂stdGaussian E) =
      Real.exp (- ‖u i - u j‖ ^ 2 / 2) from fun i j => gaussian_cos_integral _] at h
  exact h

/-- Positive semidefiniteness of the Gaussian kernel for any nonnegative bin
parameter. The points need not be distinct. -/
theorem gaussian_kernel_posSemidef {M : Matrix ι ι ℝ} (v : ι → E)
    (hv : ∀ i j, M i j = ‖v i - v j‖ ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    (Matrix.of fun i j => Real.exp (- t * M i j)).PosSemidef := by
  convert expected_gram_posSemidef (fun i => Real.sqrt (2 * t) • v i) using 1
  ext i j
  simp only [Matrix.of_apply, hv, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, Real.sq_sqrt (by positivity : 0 ≤ 2 * t)]
  ring_nf

/-- The box and score inequalities for the exponential kernel. -/
theorem exp_kernel_upper (x : ℝ) : 1 - Real.exp (-x) ≤ x := by
  linarith only [Real.add_one_le_exp (-x)]

theorem exp_kernel_lower {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ 1 - Real.exp (-x) := by
  have h : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
    simpa [Finset.sum_range_succ, Nat.factorial] using Real.sum_le_exp_of_nonneg hx 3
  have h' : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have hb : 0 ≤ 1 - x + x ^ 2 / 2 := by nlinarith [sq_nonneg (x - 1)]
    calc
      1 ≤ (1 + x + x ^ 2 / 2) * (1 - x + x ^ 2 / 2) := by
        nlinarith [sq_nonneg (x ^ 2)]
      _ ≤ Real.exp x * (1 - x + x ^ 2 / 2) := mul_le_mul_of_nonneg_right h hb
      _ = _ := mul_comm _ _
  linarith

theorem exp_kernel_score {x p ε t : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p)
    (ht : 0 ≤ t) (htp : t * p ≤ ε) :
    t * ((2 - ε / 2) * min p x - x) ≤ 1 - Real.exp (-(t * x)) := by
  have h0 := mul_nonneg ht (le_min hp hx)
  have hm := mul_le_mul_of_nonneg_left (min_le_right p x) ht
  have he : t * min p x ≤ ε :=
    (mul_le_mul_of_nonneg_left (min_le_left _ _) ht).trans htp
  calc
    _ ≤ t * min p x - (t * min p x) ^ 2 / 2 := by
      nlinarith only [hm, mul_le_mul_of_nonneg_right he h0]
    _ ≤ 1 - Real.exp (-(t * min p x)) := exp_kernel_lower h0
    _ ≤ _ := sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hm)) _

end ThinTrees
