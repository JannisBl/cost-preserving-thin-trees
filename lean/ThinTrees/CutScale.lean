module

public import ThinTrees.Branch

@[expose] public section
/-! # The saving from the adaptive split test -/

noncomputable section
namespace ThinTrees.Site
open Filter Finset
variable {n m t a b r : ℕ}

theorem saving : ∀ᶠ t : ℕ in atTop,
    0 < kappa t ∧ 4 * (kappa t : ℝ) * Real.sqrt t ≤ tau t := by
  filter_upwards [eventually_gt_atTop 0,
    rate_limit.eventually (gt_mem_nhds (show (0:ℝ) < 1/8 by norm_num))] with t ht h
  change rate t < 1/8 at h
  have ht' : 0 < (t:ℝ) := by positivity
  have h1 : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have hk : (kappa t : ℝ) ≤ 2 * (t:ℝ)^(1/3:ℝ) := by
    unfold kappa
    linarith only [Real.one_le_rpow h1 (by norm_num : (0:ℝ) ≤ 1/3),
      Nat.ceil_lt_add_one (by positivity : 0 ≤ (t:ℝ)^(1/3:ℝ))]
  refine ⟨by unfold kappa; positivity,?_⟩
  calc
    _ ≤ 4 * (2 * (t:ℝ)^(1/3:ℝ)) * Real.sqrt t := by gcongr
    _ = 8 * rate t * (t:ℝ)^(7/8:ℝ) := by
      rw [Real.sqrt_eq_rpow,rate, mul_assoc (4:ℝ),mul_assoc (2:ℝ),mul_assoc (8:ℝ),
        ← Real.rpow_add ht', ← Real.rpow_add ht']
      norm_num
      ring
    _ ≤ (t:ℝ)^(7/8:ℝ) := mul_le_of_le_one_left (by positivity) (by linarith)
    _ ≤ _ := Nat.le_ceil _

theorem ceiling_bound (ha : 0 < a) (τ : ℝ) (hn : 0 ≤ τ) :
    τ/2 * Real.sqrt a ≤ τ * a / ⌈(a:ℝ)^(1/4:ℝ)⌉₊ := by
  have h1 : 1 ≤ (a:ℝ) := by exact_mod_cast ha
  have h2 : 1 ≤ Real.sqrt a := by simpa using Real.sqrt_le_sqrt h1
  have hc : (⌈(a:ℝ)^(1/4:ℝ)⌉₊ : ℝ) ≤ 2 * Real.sqrt a := by
    have hu : (a:ℝ)^(1/4:ℝ) ≤ Real.sqrt a := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    linarith only [hu,h2,Nat.ceil_lt_add_one (by positivity : 0 ≤ (a:ℝ)^(1/4:ℝ))]
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ τ/2 * Real.sqrt a * (2 * Real.sqrt a) := by gcongr
    _ = _ := by rw [show τ/2 * Real.sqrt a * (2 * Real.sqrt a) = τ * Real.sqrt a ^2 by ring,
                      Real.sq_sqrt (by positivity)]

theorem saving_mul (hb : b ≤ 2 * (t * (a + r)))
    (hk : 4 * (kappa t : ℝ) * Real.sqrt t ≤ tau t) (ht : (tau t : ℝ) ≤ t) :
    (kappa t : ℝ) * Real.sqrt b ≤ (tau t : ℝ)/2 * Real.sqrt a + (t:ℝ) * r := by
  have h : (b:ℝ) ≤ 2 * ((t:ℝ) * (a + (r:ℝ))) := by exact_mod_cast hb
  have hr : (r:ℝ) ≤ (r:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) r
  have hs : Real.sqrt b ≤ 2 * Real.sqrt t * (Real.sqrt a + (r:ℝ)) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,h.trans ?_⟩
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have he : (a:ℝ) + r ≤ (Real.sqrt a + (r:ℝ))^2 := by
      nlinarith only [Real.sq_sqrt (Nat.cast_nonneg a),hr,
        mul_nonneg (Real.sqrt_nonneg a) (Nat.cast_nonneg (α := ℝ) r)]
    nlinarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) t),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) t) (sq_nonneg (Real.sqrt a + (r:ℝ)))]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (kappa t))
    _ = 2 * kappa t * Real.sqrt t * (Real.sqrt a + (r:ℝ)) := by ring
    _ ≤ (tau t : ℝ)/2 * (Real.sqrt a + (r:ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ _ := by rw [mul_add]; gcongr; linarith [Nat.cast_nonneg (α := ℝ) t]

variable (P : Site n m) (s : Fin (n+1) → Bool)

/-- The estimate needs only the two pure shores of the queried cut. -/
theorem cut_bound (y : Bool)
    (hp : ¬ P.Test t (tau t) (P.pureSites s y) (P.pureSites s (!y)))
    (hy : (P.pureSites s y).card ≤ (P.pureSites s (!y)).card) :
    (tau t : ℝ)/2 * Real.sqrt (P.pureSites s y).card ≤
      P.crossings s + (t:ℝ) * ((P.omitted s).card - 1 : ℕ) := by
  rcases Nat.eq_zero_or_pos (P.pureSites s y).card with h|h
  · rw [h,Nat.cast_zero,Real.sqrt_zero,mul_zero]
    unfold crossings
    positivity
  refine (ceiling_bound h (tau t) (Nat.cast_nonneg _)).trans (le_of_not_gt fun hbad => ?_)
  apply hp
  refine ⟨P.apart s y,h,hy,?_⟩
  rw [P.between_eq, P.omitted_eq]
  exact hbad

theorem stable_bound (hp : P.Stable t) (y : Bool)
    (hy : (P.pureSites s y).card ≤ (P.pureSites s (!y)).card) :
    (tau t : ℝ)/2 * Real.sqrt (P.pureSites s y).card ≤
      P.crossings s + (t:ℝ) * ((P.omitted s).card - 1 : ℕ) :=
  P.cut_bound s y (hp _ _) hy

theorem branch_lower (t : ℕ) :
    (t:ℝ) * ((P.omitted s).card - 1 : ℕ) ≤ P.branchCost s t := by
  unfold branchCost
  split
  · gcongr; omega
  · rename_i h
    rw [show (P.omitted s).card - 1 = 0 by omega]; simp

end ThinTrees.Site
