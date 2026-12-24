module

public import ThinTrees.FormDerivative

@[expose] public section

/-! # The curvature bound in the matrix response argument -/

noncomputable section
namespace ThinTrees.Form

open Matrix NormedSpace
open scoped Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem diagonal_bound {G : Matrix ι ι ℝ} (hg : G.IsHermitian)
    (hg2 : (1-G^2).PosSemidef) (d : ι → ℝ) (v : ℝ) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    integrand (diagonal d) G v ≤ (exp (diagonal d)).trace := by
  have hsymm (i j : ι) : G j i = G i j := by simpa using hg.apply i j
  have hrow (i : ι) : ∑ j, G i j ^ 2 ≤ 1 := by
    have h := hg2.diag_nonneg (i := i)
    rw [Matrix.sub_apply, Matrix.one_apply_eq, sq, Matrix.mul_apply] at h
    simp_rw [fun j => hsymm i j] at h
    simpa only [sq] using sub_nonneg.mp h
  have hsum : (∑ i, ∑ j, Real.exp (d i) * G i j ^ 2) ≤ ∑ i, Real.exp (d i) := by
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (hrow i)
  have hsum' : (∑ i, ∑ j, Real.exp (d j) * G i j ^ 2) ≤ ∑ j, Real.exp (d j) := by
    rw [Finset.sum_comm]
    refine le_trans (le_of_eq ?_) hsum
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsymm i j]
  have havg : (1-v) * (∑ i, ∑ j, Real.exp (d i) * G i j ^ 2) +
      v * (∑ i, ∑ j, Real.exp (d j) * G i j ^ 2) ≤ ∑ i, Real.exp (d i) := by
    linarith only [mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hv.2),
      mul_le_mul_of_nonneg_left hsum' hv.1]
  rw [Matrix.exp_diagonal, Matrix.trace_diagonal]
  simp only [Pi.coe_exp, ← Real.exp_eq_exp_ℝ]
  apply le_trans _ havg
  simp only [integrand, ← Matrix.diagonal_smul, Matrix.exp_diagonal, Matrix.trace,
    Matrix.diag_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [Matrix.mul_apply]
  apply Finset.sum_le_sum
  intro j _
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, hsymm i j]
  simp only [Pi.coe_exp, Pi.smul_apply, smul_eq_mul, ← Real.exp_eq_exp_ℝ]
  have h : Real.exp ((1-v)*d i + v*d j) ≤ (1-v)*Real.exp (d i) + v*Real.exp (d j) :=
    convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) (sub_nonneg.mpr hv.2) hv.1 (by ring)
  rw [Real.exp_add] at h
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (G i j))]

/-- Work in an eigenbasis of K. Squared entries of G are the weights
on the scalar exponential inequality. -/
theorem integrand_le {K G : Matrix ι ι ℝ} (hk : K.IsHermitian) (hg : G.IsHermitian)
    (hg2 : (1-G^2).PosSemidef) (v : ℝ) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    integrand K G v ≤ (exp K).trace := by
  let U := Unitary.conjStarAlgAut ℝ _ hk.eigenvectorUnitary
  let W := U.symm G
  have he : U W = G := U.apply_symm_apply G
  have hw : W.IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr
    ((Matrix.isHermitian_iff_isSelfAdjoint.mp hg).map U.symm)
  have hw2 : (1-W^2).PosSemidef := by
    have h : (U (1-W^2)).PosSemidef := by rwa [map_sub, map_pow, map_one, he]
    unfold U at h
    rw [Unitary.conjStarAlgAut_apply,
      Unitary.isUnit_coe.posSemidef_star_right_conjugate_iff] at h
    exact h
  have heq : K = U (diagonal hk.eigenvalues) := by simpa [U] using hk.spectral_theorem
  rw [heq, ← he]
  simp only [integrand, ← map_smul, U, exp_conjugate, ← map_mul, trace_conjugate]
  exact diagonal_bound hw hw2 _ v hv

theorem second_le {K G : Matrix ι ι ℝ} (hk : K.IsHermitian) (hg : G.IsHermitian)
    (hg2 : (1-G^2).PosSemidef) :
    (∫ v in (0:ℝ)..1, integrand K G v) ≤ (exp K).trace := by
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
    ((integrand_continuous K G).intervalIntegrable _ _) intervalIntegrable_const
    (integrand_le hk hg hg2)
  simpa using h

end ThinTrees.Form
