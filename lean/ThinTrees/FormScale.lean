module

public import ThinTrees.FormClasses

@[expose] public section

/-! # The uniform cutoff for the price estimate -/

noncomputable section
namespace ThinTrees.Form
open Filter
variable {C K : ℝ}

structure Small (t : ℕ) (C K : ℝ) : Prop where
  pos : 0 < t
  k : 0 < (kappa t : ℝ)
  clusters : 20 * (gamma t : ℝ)^2 * C * Real.log (2 * gamma t) / t ≤ 1/16
  groups : 20 * (gamma t : ℝ)^2 * C * K / kappa t ≤ 1/16
  maxima : 20 * (gamma t : ℝ)^2 * C * K ≤ allowance t

theorem eventually_small (hc : 0 ≤ C) (hk : 0 ≤ K) :
    ∀ᶠ t : ℕ in atTop, Small t C K := by
  have hm : Tendsto (fun t : ℕ => (t:ℝ)^(1/12:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,hm.eventually (eventually_ge_atTop (5120*C)),
    hm.eventually (eventually_ge_atTop (1280*C*K))] with t ht h1 h2
  let r := (t:ℝ)^(1/12:ℝ)
  have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have hr : 1 ≤ r := Real.one_le_rpow ht' (by norm_num)
  have hr' : 0 < r := by linarith only [hr]
  have hg : r ≤ (gamma t : ℝ) := Nat.le_ceil _
  have hg' : (gamma t : ℝ) ≤ 2*r := by
    unfold gamma
    linarith only [Nat.ceil_lt_add_one hr'.le,hr]
  have h3 : r ^ 3 ≤ (allowance t : ℝ) := by
    rw [show r ^ 3 = (t:ℝ)^(1/4:ℝ) by
      rw [show r = (t:ℝ)^(1/12:ℝ) from rfl,← Real.rpow_mul_natCast (by positivity)]
      norm_num]
    exact Nat.le_ceil _
  have h4 : r ^ 4 ≤ (kappa t : ℝ) := by
    rw [show r ^ 4 = (t:ℝ)^(1/3:ℝ) by
      rw [show r = (t:ℝ)^(1/12:ℝ) from rfl,← Real.rpow_mul_natCast (by positivity)]
      norm_num]
    exact Nat.le_ceil _
  have h4' : r ^ 4 ≤ (t:ℝ) := by
    rw [show r = (t:ℝ)^(1/12:ℝ) from rfl,← Real.rpow_mul_natCast (by positivity)]
    exact (Real.rpow_le_rpow_of_exponent_le ht' (by norm_num : (1/12:ℝ) * ↑(4:ℕ) ≤ 1)).trans_eq
      (Real.rpow_one _)
  have hκ := (show 0 < r ^ 4 by positivity).trans_le h4
  have hh : 20 * (gamma t : ℝ)^2 * C * K ≤ r^3 / 16 := by
    calc
      _ ≤ 20 * (2*r)^2 * C * K := by gcongr
      _ = r^2 * (1280*C*K) / 16 := by ring
      _ ≤ r^2 * r / 16 := by gcongr
      _ = _ := by ring
  refine ⟨ht,hκ,?_,?_,hh.trans (by linarith only [h3,show 0 ≤ r^3 by positivity])⟩
  · rw [div_le_iff₀ (by positivity : 0 < (t:ℝ))]
    have hlog : Real.log (2 * gamma t) ≤ 4*r := by
      have hg0 : 0 < (gamma t : ℝ) := hr'.trans_le hg
      linarith only [Real.log_le_sub_one_of_pos (show 0 < 2 * (gamma t : ℝ) by positivity),hg']
    calc
      _ ≤ 20 * (gamma t : ℝ)^2 * C * (4*r) := by gcongr
      _ ≤ 20 * (2*r)^2 * C * (4*r) := by gcongr
      _ = r^3 * (5120*C) / 16 := by ring
      _ ≤ r^3 * r / 16 := by gcongr
      _ ≤ _ := by linarith only [h4']
  · rw [div_le_iff₀ hκ]
    have h34 : r^3 ≤ r^4 := pow_le_pow_right₀ hr (by norm_num)
    linarith only [h34,h4,hh]

variable {t : ℕ}

theorem Small.payoff (hs : Small t C K) {D D₀ Z H P : ℝ}
    (hd : 0 ≤ D) (hd' : D ≤ 1.01 * D₀) (hz : 0 ≤ Z) (hh : 0 ≤ H)
    (hp : P ≤ D / 2 + 20 * gamma t *
        (C * gamma t * Real.log (2 * gamma t) * D / t +
          C * gamma t * (K * (H + (D + Z) / (kappa t : ℝ))))) :
    D₀ / 4 ≤ D₀ + Z - P + allowance t * H := by
  have hP : P ≤ D/2 + (20 * (gamma t : ℝ)^2 * C * Real.log (2 * gamma t) / t) * D +
      (20 * (gamma t : ℝ)^2 * C * K) * H +
      (20 * (gamma t : ℝ)^2 * C * K / kappa t) * (D + Z) := by
    exact hp.trans_eq (by ring)
  linarith only [hP,mul_le_mul_of_nonneg_right hs.clusters hd,
    mul_le_mul_of_nonneg_right hs.groups (add_nonneg hd hz),
    mul_le_mul_of_nonneg_right hs.maxima hh,hd,hd',hz]

end ThinTrees.Form
