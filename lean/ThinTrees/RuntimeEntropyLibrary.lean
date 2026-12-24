module

public import ThinTrees.RuntimeEntropyBisect
public import ThinTrees.LibrarySize

@[expose] public section

/-! # Identity with the estimate used in the prize algorithm

At every target, the ordered threshold machine gives the same answer
as the library procedure. The bisection therefore preserves the exact
estimate used by the rational halving rule.
-/

namespace ThinTrees.RuntimeThreshold
open Midpoint Midpoint.Program Marginal PrizeAlgorithm
open Turing.MultiTapeTM ComputableInPolyTime
open RuntimeEntropy (code)

variable (M : DenseLP.Machine)

def halfEstimate (rs : List Line) (g d : ℕ) (u : List Bool) (ε m r : ℚ) :=
  estimate M rs g d u ε m r (ε^2 / (16 * (u.length : ℚ)))

theorem halfEstimate_time {X : Type} {enc : X ↪ List Bool} {g d : X → ℕ}
    {ε m r : X → ℚ} {rs : X → List Line} {u : X → List Bool}
    (hs : ComputableInPolyTime rs enc (encList encLine))
    (hg : ComputableInPolyTime g enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hu : ComputableInPolyTime u enc encBits) (he : ComputableInPolyTime ε enc encRat)
    (hm : ComputableInPolyTime m enc encRat) (hr : ComputableInPolyTime r enc encRat) :
    ComputableInPolyTime (fun i => halfEstimate M (rs i) (g i) (d i) (u i) (ε i) (m i) (r i))
      enc encRat := by
  have hn := rat_natCast.comp (unary_to_binary.comp (length_bits.comp hu))
  exact estimate_time M hs hg hd hu he hm hr
    (rat_div' (rat_pow' he (const 2)) (rat_mul' (const 16) hn))

variable {n : ℕ} {O : Label n} {G D : Type} [Fintype G] [Fintype D]
    (R : Program (↥O × Bool) ↥O G D) (U S : Label n)
    (hd : R.Data (signs O S)) (hc : Threshold.Coeffs R)
    {ε : ℚ} (hε : (ε : ℝ) = R.ε)

include hd hc hε

theorem execute_library (b ω r : ℚ) (hω : 0 < ω) :
    execute M (explicitRows R (signs O S) (free O U)) (Fintype.card G) (Fintype.card D)
      (code (free O U)) ε b ω r = (libraryOracles n).tests R U S b ω r := by
  rw [execute_eq M R _ _ hd hc ε b ω r hω]
  change _ = (verifiedSolvers n).tests R U S b ω r
  have h : Nonempty (Fintype G × Fintype D) := ⟨inferInstance,inferInstance⟩
  have he : Function.invFun (fun q : ℚ => (q : ℝ)) R.ε = ε := by
    rw [← hε,Function.leftInverse_invFun (Rat.cast_injective (α := ℝ))]
  unfold LocalSolvers.tests
  rw [dite_eq_left h,he]
  have hg : h.some.1 = (inferInstance : Fintype G) := Subsingleton.elim _ _
  have hb : h.some.2 = (inferInstance : Fintype D) := Subsingleton.elim _ _
  rw [hg,hb]
  rfl

theorem halfEstimate_eq {m : ℚ} (hm : R.M ≤ (m : ℝ)) (hO : O.Nonempty) (r : ℚ) :
    halfEstimate M (explicitRows R (signs O S) (free O U)) (Fintype.card G) (Fintype.card D)
      (code (free O U)) ε m r =
      MoveSearch.estimate ((libraryOracles n).tests R) m r ε O U S := by
  have hn : (code (free O U)).length = O.card := by rw [RuntimeEntropy.code_eq,List.length_ofFn,
    Fintype.card_coe]
  have h₁ : 1 ≤ m := by exact_mod_cast (one_le_M.trans hm : (1 : ℝ) ≤ m)
  have he : 0 < ε := by exact_mod_cast (hε.symm ▸ R.eps_pos : (0 : ℝ) < ε)
  have hsize := Finset.card_pos.mpr hO
  have hv : 0 < ε^2 / (16 * (O.card : ℚ)) := by positivity
  have hp : 0 < m := zero_lt_one.trans_le h₁
  rw [halfEstimate,hn,estimate,upper,ite_eq_left h₁,accuracy,ite_eq_left hv,
    MoveSearch.estimate,Midpoint.Program.optimize,Midpoint.Program.optimize]
  exact congrArg (fun f => Optimization.bisect f m (ε^2 / (16 * (O.card : ℚ))))
    (funext fun b => execute_library M R U S hd hc hε b _ _ (by positivity))

end ThinTrees.RuntimeThreshold
