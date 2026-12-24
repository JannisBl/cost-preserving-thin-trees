module

public import Mathlib

@[expose] public section

/-!
# Explicit constants in the density estimate of Lemma 3.5
-/

noncomputable section
namespace ThinTrees.Clusters

/-- Solve the implicit inequality using 1 + 2x ≤ 4b exp(x/(2b)). -/
lemma ratio_bound {x b : ℝ} (hx : 0 ≤ x) (hb : 1 ≤ b)
    (h : x ≤ b * Real.log (1 + 2 * x)) :
    x ≤ 2 * b * Real.log (4 * b) := by
  have hb' : 0 < b := by linarith
  have hs : 1 + 2 * x ≤ 4 * b * Real.exp (x / (2 * b)) := by
    calc
      _ ≤ 2 * b * (1 + x / b) := by field_simp; linarith
      _ ≤ 4 * b * (x / (2 * b) + 1) := by field_simp; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity)
  have hl := Real.log_le_log (by positivity) hs
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp] at hl
  have he : b * (x / (2 * b)) = x / 2 := by field_simp
  linarith only [h, he, mul_le_mul_of_nonneg_left hl hb'.le]

/-- With θ = ε⁴/16, one has b = 32/θ² = 8192/ε⁸. -/
lemma count_bound {ε m r : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (hm : 0 ≤ m) (hr : 0 < r)
    (h : m * (ε ^ 4 / 16) ^ 2 ≤
      16 * r * Real.log (1 + 2 * m / r) + m * (ε ^ 4 / 16) ^ 2 / 2) :
    m ≤ 245760 * (ε ^ 8)⁻¹ * Real.log (2 / ε) * r := by
  let b := 8192 / ε ^ 8
  have hb : 1 ≤ b := by
    unfold b
    rw [le_div_iff₀ (by positivity)]
    linarith [pow_le_one₀ (n := 8) hε.le hε']
  have he : m / r ≤ b * Real.log (1 + 2 * (m / r)) := by
    rw [← mul_div_assoc]
    set L := Real.log (1 + 2 * m / r)
    unfold b
    field_simp
    linarith only [h]
  have hl : Real.log (4 * b) ≤ 15 * Real.log (2 / ε) := by
    have hp : 4 * b ≤ (2 / ε) ^ 15 := by
      unfold b
      rw [div_pow]
      field_simp
      linarith only [pow_le_one₀ (n := 7) hε.le hε']
    have hb' : 0 < b := by linarith
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by positivity) hp
  apply (div_le_iff₀ hr).mp
  refine (ratio_bound (div_nonneg hm hr.le) hb he).trans ?_
  calc
    _ ≤ 2 * b * (15 * Real.log (2 / ε)) := by gcongr
    _ = _ := by unfold b; ring

end ThinTrees.Clusters
