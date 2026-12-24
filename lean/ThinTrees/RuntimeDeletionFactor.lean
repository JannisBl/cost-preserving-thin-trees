module

public import ThinTrees.RuntimeDeletionData

@[expose] public section

/-! # Integer ceilings and the LP comparison threshold

At fixed exponents the trial powers are polynomially bounded. Scanning
the unary list in order and returning its first success implements the
same minimum as the finite-set definition, with zero as the fallback.
-/

namespace ThinTrees.Runtime.Deletion

open Turing.MultiTapeTM ComputableInPolyTime

theorem trials (t a u : ℕ) :
    ((List.range (t+1)).filter (fun k => decide (t^a ≤ k^u))).getD 0 0 = up t a u := by
  let l := (List.range (t+1)).filter (fun k => decide (t^a ≤ k^u))
  have hl : l.toFinset = powers t a u := by ext; simp [l,powers]
  have hs : List.Pairwise (· < ·) l := List.pairwise_lt_range.filter _
  change l.getD 0 0 = _
  cases h : l with
  | nil =>
    rw [h] at hl
    simp [up,← hl]
  | cons j js =>
    rw [h] at hl hs
    have hh : j ∈ powers t a u := by rw [← hl]; simp
    rw [up,dite_eq_left (show (powers t a u).Nonempty from ⟨j,hh⟩)]
    change j = _
    refine le_antisymm (Finset.le_min' _ _ j ?_) (Finset.min'_le _ _ hh)
    intro k hk
    rw [← hl,List.mem_toFinset] at hk
    rcases List.mem_cons.mp hk with rfl|hk
    · exact le_rfl
    exact ((List.pairwise_cons.mp hs).1 k hk).le

theorem up_time (a u : ℕ) : ComputableInPolyTime (fun t => up t a u) encUnary encUnary := by
  have ha := (Time.Poly.id.pow a).unary
  have hu := (Time.Poly.id.pow u).unary
  have he := unary_le' (ha.comp (fst encUnary encUnary)) (hu.comp (snd encUnary encUnary))
  have hl := filterWith he id' (range.comp unary_succ)
  simp_rw [← trials]
  exact listGetDWithInput hl (const 0) 0

theorem factor_time {X : Type} {enc : X ↪ List Bool} {t N : X → ℕ}
    (ht : ComputableInPolyTime t enc encUnary) (hN : ComputableInPolyTime N enc encUnary) :
    ComputableInPolyTime (fun i => rationalFactor (t i) (N i)) enc encRat := by
  have hn := rat_natCast.comp unary_to_binary
  exact rat_div' (hn.comp ((up_time 1 3).comp ht)) (hn.comp ((up_time 1 2).comp hN))

end ThinTrees.Runtime.Deletion
