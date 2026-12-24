module

public import ThinTrees.RuntimeSigningData
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

@[expose] public section

/-! # The algorithmic signing interface

The verified OpenAI stack machine supplies this interface in the linked theorem.
Outer products, including normalization of the rational entries, are
computed by the machine constructed here. Its output is the membership
mask of the positive set used by the face routine.
-/

namespace ThinTrees.Discrepancy
open Turing.MultiTapeTM SigningData

abbrev SigningData.encInput : Input ↪ List Bool := encList (encList (encList encRat))
abbrev SigningData.encVectors : Vectors ↪ List Bool := encList (encList encRat)

/-- The algorithmic rank-one signing guarantee with constant 40. One fixed
machine computes the same function appearing in the correctness guarantee
for every family size and dimension. Its runtime is bounded on all lists. -/
structure PolySigning where
  run : Input → List Bool
  correct : Correct run
  time : ComputableInPolyTime run encInput encBits

namespace SigningData

open ComputableInPolyTime in
theorem outerTime : ComputableInPolyTime outer encVectors encInput := by
  have row : ComputableInPolyTime
      (fun x : List ℚ × ℚ => x.1.map fun b => x.2 * b)
      (encProd (encList encRat) encRat) (encList encRat) :=
    mapWith rat_mul (snd _ _) (fst _ _)
  exact map (mapWith row id' id')

end SigningData

namespace PolySigning
variable (S : PolySigning)

/-- Interpret labels in the order in which their rows occur. -/
def matrixSigningAt (order : Numbering) : MatrixSigning :=
  Correct.toMatrixSigning S.correct order

/-- Conventional numbering for uses of the abstract API that omit row labels. -/
noncomputable def matrixSigning : MatrixSigning := S.matrixSigningAt Fintype.equivFin

def signVectors (q : Vectors) : List Bool := S.run (outer q)

theorem vectorTime : ComputableInPolyTime S.signVectors encVectors encBits :=
  S.time.comp outerTime

theorem vectorSigns {E D : Type} [Fintype E] [Fintype D] (order : Numbering) (q : E → D → ℚ) :
    S.signVectors (vectors (order E) (order D) q) =
      mask order (((S.matrixSigningAt order).signer E D).run q) :=
  Correct.vectorSigns S.correct order q

end PolySigning
end ThinTrees.Discrepancy
