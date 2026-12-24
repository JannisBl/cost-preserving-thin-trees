module

public import ThinTrees.DemandCertificate
public import ThinTrees.DemandSplit

@[expose] public section

/-! # The complete metric test, Section 2.4

Test first with no deletion and then once for each site. Each failed
normalized program gives an admissible refinement. If all tests pass,
the same demands satisfy the claimed bound for every original cut.
-/

noncomputable section
namespace ThinTrees.Site.Demand
open Finset Filter

variable {n m t N : ℕ} {P : Site n m} {G : Graph (n+1) m}

theorem test (M : Demand P N) (A : Tails P t) (hc : P.Compatible G) (hN : 0 < N)
    (hs : SmallLoss t) (ht : (tau t:ℝ) ≤ t) (hk : (kappa t:ℝ) ≤ 2 * Real.sqrt t) :
    (∃ U W, P.Test t (tau t) U W) ∨ (M.Passes A ∧ M.Certificate G t) := by
  by_cases h : M.Passes A
  · exact Or.inr ⟨h,h.certificate hc hN hk⟩
  unfold Passes at h
  push Not at h
  obtain ⟨D,hD,hfail⟩ := h
  exact Or.inl (failed_split hN hs ht hD hfail)

def AllTests (t : ℕ) : Prop :=
    ∀ {n m : ℕ} {P : Site n m} {G : Graph (n+1) m},
      P.Compatible G → P.Sparse t → ∃ A : Tails P t, ∀ {N : ℕ}, 0 < N → ∀ M : Demand P N,
        (∃ U W, P.Test t (tau t) U W) ∨ (M.Passes A ∧ M.Certificate G t)

theorem metric_tests : ∀ᶠ t : ℕ in atTop, AllTests t := by
  filter_upwards [small_loss,tau_small] with t hs ht
  intro n m P G hc hp
  obtain ⟨A⟩ := tails hp
  have hk : (kappa t:ℝ) ≤ 2 * Real.sqrt t := by
    rw [Real.sqrt_eq_rpow]
    exact (kappa_power ht.1).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ht.1) (by norm_num)) (by norm_num))
  have hτ : (tau t:ℝ) ≤ t := by linarith [ht.2,Nat.cast_nonneg (α:=ℝ) (tau t)]
  exact ⟨A,fun hN M ↦ M.test A hc hN hs hτ hk⟩

end ThinTrees.Site.Demand
