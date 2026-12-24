module

public import ThinTrees.SigningTimePrices

@[expose] public section

/-! # Computing the pruning size with an integer guard -/

noncomputable section
namespace ThinTrees.Refined.Prices
open Form

variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  {A : Refined T} (v : Prices A) (hn : 0 < n) (ht : 0 < t)

include ht in
theorem count_le : v.count hn ≤ t :=
  (Nat.sub_le _ _).trans (v.lowest_spec hn ht).2.1

include ht in
theorem supports (hb : 1 ≤ v.count hn) :
    A.pool.Strength (v.count hn + 2*(allowance t:ℝ)) := by
  have hsum : v.count hn + 2*allowance t = v.lowest hn := by
    unfold count at hb ⊢
    rw [(power_parameters t).2.1] at hb ⊢
    unfold allowance at hb ⊢
    omega
  have he : (v.count hn:ℝ) + 2*(allowance t:ℝ) = v.lowest hn := by exact_mod_cast hsum
  rw [he]
  exact (v.lowest_spec hn ht).2.2

include ht in
theorem count_lower :
    (t:ℝ)-205*(t:ℝ)^(7/8:ℝ) ≤ v.count hn := by
  have ha : 1 ≤ (t:ℝ)^(7/8:ℝ) := Real.one_le_rpow (by exact_mod_cast ht) (by norm_num)
  have hb : v.lowest hn ≤ v.count hn + 2*allowance t := by
    unfold count
    rw [(power_parameters t).2.1]
    unfold allowance
    omega
  have hc : (v.lowest hn:ℝ) ≤ v.count hn + 2*(allowance t:ℝ) := by exact_mod_cast hb
  linarith only [ha,hc,(v.lowest_spec hn ht).1,allowance_bound ht]

include ht in
theorem count_pos (hs : 205*rate t ≤ 1/4) : 1 ≤ v.count hn := by
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have h1 := mul_le_mul_of_nonneg_left (rate_bounds ht).2.2.2.2 (by norm_num : (0:ℝ) ≤ 205)
  have h2 := mul_le_mul_of_nonneg_right hs ht'.le
  exact Nat.cast_pos.mp (show (0:ℝ) < v.count hn by
    linarith only [ht',v.count_lower hn ht,h1,h2])

end ThinTrees.Refined.Prices
