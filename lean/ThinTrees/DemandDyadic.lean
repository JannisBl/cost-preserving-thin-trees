module

public import Mathlib

@[expose] public section

/-! # Dyadic grouping of the uniform logarithmic loss, Section 2.4

On 2^j x ≤ N < 2^(j+1) x, the two harmonic factors cost at most
(j+3)² (1+log x)². The geometric factor 2^(-j/2) absorbs (j+3)².
Taking x equal to the number k of long demands suffices, since k ≤ N.
-/

noncomputable section
namespace ThinTrees.Site.Demand

private lemma dyadic_decay (j : ℕ) : ((j:ℝ)+3)^4 ≤ 16^2 * (2:ℝ)^j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    by_cases hj : j < 3
    · interval_cases j <;> norm_num
    have hj' : (3:ℝ) ≤ j := by exact_mod_cast le_of_not_gt hj
    rw [Nat.cast_succ,pow_succ (2:ℝ)]
    calc
      _ ≤ ((7/6:ℝ)*((j:ℝ)+3))^4 := by gcongr; linarith
      _ ≤ 2 * ((j:ℝ)+3)^4 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ _ := by linarith only [ih]

private lemma dyadic_log {x y : ℝ} (hx : 1 ≤ x) {j : ℕ} (hy : 1 ≤ y)
    (hu : y < 2^(j+1) * x) :
    1 + Real.log (2*y) ≤ ((j:ℝ)+3) * (1 + Real.log x) := by
  have hxp : 0 < x := by linarith
  have hyp : 0 < y := by linarith
  have hh := Real.log_le_log hyp hu.le
  rw [Real.log_mul (by positivity) hxp.ne',Real.log_pow,Nat.cast_succ] at hh
  rw [Real.log_mul (by norm_num) hyp.ne']
  have h₂ : Real.log 2 ≤ 1 := by linarith [ Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hl := Real.log_nonneg hx
  linarith only [hh,h₂,hl,mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) hl,
    mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) j)]

lemma dyadic_group {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    (1 + Real.log (2*y))^2 * x / Real.sqrt y ≤ 16 * Real.sqrt x * (1 + Real.log x)^2 := by
  have hxp : 0 < x := by linarith
  have hyp := hxp.trans_le hxy
  obtain ⟨j,hl,hu⟩ := exists_nat_pow_near ((one_le_div hxp).mpr hxy)
    (show (1:ℝ) < 2 by norm_num)
  have hlow := (le_div_iff₀ hxp).mp hl
  have hlog := dyadic_log hx (hx.trans hxy) ((div_lt_iff₀ hxp).mp hu)
  have hbound : ((j:ℝ)+3)^2 * Real.sqrt x ≤ 16 * Real.sqrt y := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt hxp.le,Real.sq_sqrt hyp.le,← pow_mul]
    exact (mul_le_mul_of_nonneg_right (dyadic_decay j) hxp.le).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hlow (by norm_num))
  have hnn : 0 ≤ 1 + Real.log (2*y) :=
    add_nonneg zero_le_one (Real.log_nonneg (by linarith))
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ (((j:ℝ)+3) * (1 + Real.log x))^2 * x := by gcongr
    _ = (((j:ℝ)+3)^2 * Real.sqrt x) * (Real.sqrt x * (1 + Real.log x)^2) := by
      rw [mul_pow]
      conv_lhs => rhs; rw [← Real.mul_self_sqrt hxp.le]
      ring
    _ ≤ (16 * Real.sqrt y) * (Real.sqrt x * (1 + Real.log x)^2) := by gcongr
    _ = _ := by ring

/-- Uniform bound with the logarithmic factors written as 1+log. -/
theorem dyadic_uniform {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    (1 + Real.log (2*y))^2 * min y x / Real.sqrt y ≤
      16 * Real.sqrt x * (1 + Real.log x)^2 := by
  by_cases h : x ≤ y
  · rw [min_eq_right h]
    exact dyadic_group hx h
  have h' := le_of_not_ge h
  rw [min_eq_left h']
  refine (dyadic_group hy le_rfl).trans ?_
  have hl := Real.log_nonneg hy
  gcongr

end ThinTrees.Site.Demand
