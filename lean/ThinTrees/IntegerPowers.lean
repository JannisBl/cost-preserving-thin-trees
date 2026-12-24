module

public import ThinTrees.DemandTest

@[expose] public section

/-! # Integer-only implementation of the ceilings in Section 2 -/

namespace ThinTrees
open Finset

def powers (t a u : ℕ) := (range (t+1)).filter (fun k => t^a ≤ k^u)
def up (t a u : ℕ) := if h : (powers t a u).Nonempty then (powers t a u).min' h else 0

theorem power_trials (t a u : ℕ) : (powers t a u).card ≤ t+1 :=
  (card_filter_le _ _).trans_eq (card_range _)

theorem power_limit {a u : ℕ} (h : 0 < a) (hu : a ≤ u) (t : ℕ) :
    up t a u ≤ t ∧ up t a u = ⌈(t:ℝ)^((a:ℝ)/u)⌉₊ := by
  have hp : 0 < u := h.trans_le hu
  have ht : t^a ≤ t^u := by
    by_cases hz : t = 0
    · simp [hz,zero_pow h.ne',zero_pow hp.ne']
    exact Nat.pow_le_pow_right (by omega) hu
  have hn : t ∈ powers t a u := mem_filter.mpr ⟨mem_range.mpr (by omega),ht⟩
  have he : (powers t a u).Nonempty := ⟨_,hn⟩
  have hh (k : ℕ) : ⌈(t:ℝ)^((a:ℝ)/u)⌉₊ ≤ k ↔ t^a ≤ k^u := by
    rw [Nat.ceil_le, ← pow_le_pow_iff_left₀ (by positivity) (by positivity) hp.ne',
      ← Real.rpow_mul_natCast (by positivity),div_mul_cancel₀ _ (by positivity),
      Real.rpow_natCast]
    norm_cast
  rw [up,dite_eq_left he]
  refine ⟨min'_le _ _ hn,le_antisymm ?_ ((hh _).mpr (mem_filter.mp (min'_mem _ he)).2)⟩
  exact min'_le _ _ (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((hh t).mpr ht)),
    (hh _).mp le_rfl⟩)

theorem power_parameters (t : ℕ) :
    up t 1 12 = gamma t ∧ up t 1 4 = allowance t ∧ up t 1 3 = kappa t ∧
    up t 7 8 = tau t ∧ up t 1 2 = ⌈Real.sqrt t⌉₊ := by
  simp only [gamma,allowance,kappa,tau,Real.sqrt_eq_rpow]
  exact ⟨by simpa using (power_limit (a := 1) (u := 12) (by decide) (by decide) t).2,
    by simpa using (power_limit (a := 1) (u := 4) (by decide) (by decide) t).2,
    by simpa using (power_limit (a := 1) (u := 3) (by decide) (by decide) t).2,
    by simpa using (power_limit (a := 7) (u := 8) (by decide) (by decide) t).2,
    by simpa using (power_limit (a := 1) (u := 2) (by decide) (by decide) t).2⟩

def rationalFactor (t N : ℕ) := (up t 1 3 : ℚ) / up N 1 2

theorem rationalFactor_eq (t N : ℕ) : (rationalFactor t N : ℝ) = Site.Demand.factor t N := by
  simp [rationalFactor,Site.Demand.factor,(power_parameters t).2.2.1,(power_parameters N).2.2.2.2]

end ThinTrees
