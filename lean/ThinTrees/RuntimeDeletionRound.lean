module

public import ThinTrees.RuntimeDeletionClusterTime

@[expose] public section

/-! # Polynomial-time deletion testing and refinement, §2.4

From the oriented quotient and the two marked records of every
demand, compute either a pair of admissible shores or an empty list
certifying that all tests pass. In the latter case the demands obey
the simultaneous guarantee on the original cuts.
-/

namespace ThinTrees.Runtime.Deletion.Round
open Site Site.Demand
open DenseLP (Machine)
open Turing.MultiTapeTM ComputableInPolyTime

abbrev Shores := List (List ℕ × List ℕ)
abbrev encShores := encList (encProd encIds encIds)

def check (B : Machine) (x : Input) : Shores :=
  (scan B x).map fun q => split (x,q)

theorem check_time (B : Machine) :
    ComputableInPolyTime (check B) encInput encShores :=
  mapWith split_time id' (scan_time B)

variable {n m N t : ℕ} {P : Site n m} {G : Graph (n+1) m}
  (B : Machine) (M : Demand P N) (A : Tails P t)

theorem check_passes : check B (input M A) = [] ↔ M.Passes A := by
  rw [check,List.map_eq_nil_iff,scan_passes]

theorem check_spec (hc : P.Compatible G) (hN : 0 < N)
    (hs : SmallLoss t) (ht : (tau t:ℝ) ≤ t) (hk : (kappa t:ℝ) ≤ 2 * Real.sqrt t) :
    (check B (input M A) = [] ∧ M.Passes A ∧ M.Certificate G t) ∨
    ∃ U W, check B (input M A) = [(ids U,ids W)] ∧ P.Test t (tau t) U W := by
  rcases scan_spec B M A with ⟨he,hp⟩|⟨_,D,_,v,_,_,hd,he,_,hw,_⟩
  · exact Or.inl ⟨by rw [check,he]; rfl,hp,hp.certificate hc hN hk⟩
  have hh := Rounding.refineLP_spec M A D v hN hs ht hd hw
  refine Or.inr ⟨_,_,?_,hh⟩
  rw [check,he,List.map_singleton]
  exact congrArg (fun p => [p]) (split_spec M A D v hN)

theorem all_large (B : Machine) : ∀ᶠ t : ℕ in Filter.atTop,
    ∀ {n m N : ℕ} {P : Site n m} {G : Graph (n+1) m}, P.Compatible G → 0 < N →
    ∀ (M : Demand P N) (A : Tails P t),
    (check B (input M A) = [] ∧ M.Passes A ∧ M.Certificate G t) ∨
    ∃ U W, check B (input M A) = [(ids U,ids W)] ∧ P.Test t (tau t) U W := by
  filter_upwards [small_loss,tau_small] with t hs ht
  intro n m N P G hc hN M A
  have hk : (kappa t:ℝ) ≤ 2 * Real.sqrt t := by
    rw [Real.sqrt_eq_rpow]
    exact (kappa_power ht.1).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ht.1) (by norm_num)) (by norm_num))
  have hτ : (tau t:ℝ) ≤ t := by linarith [ht.2,Nat.cast_nonneg (α:=ℝ) (tau t)]
  exact check_spec B M A hc hN hs hτ hk

end ThinTrees.Runtime.Deletion.Round
