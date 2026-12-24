module

public import ThinTrees.ExecOracleModel
public import ThinTrees.RuntimeHalfTables

@[expose] public section

/-! # Binary data for the prize algorithm with an arbitrary matroid oracle

A unary allowance bounds the reciprocal of the accuracy. All vector
entries, powers of two, and the accuracy itself are encoded in binary.
The same graph is used for the tree point and the dominated point. -/

namespace ThinTrees.Runtime.ExecSearch
open Turing.MultiTapeTM RuntimeMarginal Marginal PrizeAlgorithm ExecOracle

abbrev Request := PrizeIncrement.Request × ℕ
abbrev encRequest := encProd PrizeIncrement.encRequest encUnary
abbrev Increment := Test → Request → Word

/-- Only the halving plans are needed once the tour is supplied. -/
def Implements {Λ : ℕ} (A : ∀ m, Half m Λ) (inc : Increment) : Prop :=
  ∀ {n m} (G : Graph (n+1) m) (d p : QVector m) (o : Test)
    (b k : ℕ) (a : State m) (O : Label m) (l : List (Ends m)) (ε : ℚ) (v : ℕ),
      O ≠ ∅ → ListsPairs O l → 0 < ε → ε⁻¹ ≤ (v:ℚ) →
      inc o (Halving.request G d p b k a O l ε,v) =
        maskOf (((A m).run b k a O l p ε).run (fun I => o (maskOf I)))

abbrev Job := SignedInput × ℚ × ℕ
abbrev encJob := encProd encSignedInput (encProd encRat encUnary)
abbrev Instance := Job × List ℚ
abbrev encInstance := encProd encJob DenseLP.Binary.encVec
abbrev Trial := Job × Word × ℕ
abbrev encTrial := encProd encJob (encProd encBits encUnary)
abbrev Call := Trial × PrizeLevels.Level
abbrev encCall := encProd encTrial PrizeLevels.encLevel

def input {n m : ℕ} (G : Graph n m) (x d p : QVector m) (η : ℚ) : Instance :=
  (((point G d,List.ofFn p),η,⌈η⁻¹⌉₊),List.ofFn x)

end ThinTrees.Runtime.ExecSearch
