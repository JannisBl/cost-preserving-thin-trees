module

public import ThinTrees.Site
public import ThinTrees.Tests

@[expose] public section

/-! # Geometric series for the loss from inner descents, Section 2.3 -/

noncomputable section
namespace ThinTrees.Site

open Filter
variable {r a s t : ℕ}

def decay (r : ℕ) := (r:ℝ) ^ (-(1/4:ℝ))
def reserve (t r : ℕ) := (t:ℝ) - 100 * tau t * decay r

theorem reserve_upper (t r : ℕ) : reserve t r ≤ t :=
  sub_le_self _ (by unfold decay; positivity)

theorem reserve_lower (hr : 1 ≤ r) : (t:ℝ) - 100 * tau t ≤ reserve t r := by
  apply sub_le_sub_left
  exact mul_le_of_le_one_right (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos
    (by exact_mod_cast hr) (by norm_num))

theorem reserve_outer (ha : 0 < a) (hr : a ≤ r) : reserve t a ≤ reserve t r := by
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast hr) (by norm_num)

theorem reserve_inner (ha : 0 < a) (hs : 0 < s) (hs' : a ≤ 2*s) (hr : 10*a ≤ 7*r) :
    reserve t a ≤ reserve t r - splitLoss (tau t) s := by
  have h1 : 20 * decay r ≤ 19 * decay a := by
    have h : (20/19:ℝ)^4 * a ≤ r := by
      have h' : 10 * (a:ℝ) ≤ 7*r := by exact_mod_cast hr
      linarith
    have hh := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (20/19:ℝ)^4 * a)
      h (by norm_num : -(1/4:ℝ) ≤ 0)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul (by positivity),
      show (↑(4:ℕ):ℝ) * -(1/4) = -1 by norm_num, Real.rpow_neg_one] at hh
    unfold decay
    linarith only [hh]
  have h2 : decay s ≤ 2 * decay a := by
    have h : (1/2:ℝ)^4 * a ≤ s := by
      have h' : (a:ℝ) ≤ 2*s := by exact_mod_cast hs'
      linarith
    have hh := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (1/2:ℝ)^4 * a)
      h (by norm_num : -(1/4:ℝ) ≤ 0)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul (by positivity),
      show (↑(4:ℕ):ℝ) * -(1/4) = -1 by norm_num, Real.rpow_neg_one] at hh
    unfold decay
    linarith only [hh]
  have h3 : splitLoss (tau t) s ≤ 2 * (tau t : ℝ) * decay s := by
    rw [decay, Real.rpow_neg (by positivity), ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (Nat.le_ceil _)
  have h4 : 100 * decay r + 2 * decay s ≤ 100 * decay a := by
    linarith only [h1, h2, show 0 ≤ decay a by unfold decay; positivity]
  unfold reserve
  linarith only [mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) (tau t)),h3]

theorem tau_upper (ht : 1 ≤ t) : (tau t : ℝ) ≤ 2 * (t:ℝ)^(7/8:ℝ) := by
  have h : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  unfold tau
  linarith only [Real.one_le_rpow h (by norm_num : (0:ℝ) ≤ 7/8),
    Nat.ceil_lt_add_one (by positivity : 0 ≤ (t:ℝ)^(7/8:ℝ))]

theorem tau_small : ∀ᶠ t : ℕ in atTop, 0 < t ∧ 200 * (tau t : ℝ) ≤ t := by
  filter_upwards [eventually_gt_atTop 0,
    rate_limit.eventually (gt_mem_nhds (show (0:ℝ) < 1/400 by norm_num))] with t ht h
  change rate t < 1/400 at h
  refine ⟨ht,?_⟩
  linarith only [mul_lt_mul_of_pos_right h (show 0 < (t:ℝ) by positivity),
    (rate_bounds ht).2.2.2.2, tau_upper ht]

end ThinTrees.Site
