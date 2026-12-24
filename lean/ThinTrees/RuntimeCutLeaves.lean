module

public import ThinTrees.RuntimeCutSplit

@[expose] public section

/-! # Flat representation of the factors of the recursive product

A leaf retains the quotient graph, the inherited label set and the zero
set. The order is depth first, with the restriction before the contraction.
-/

namespace ThinTrees.Runtime.TightSearch
open CostLP Finset Turing.MultiTapeTM

abbrev Leaf := GraphData × List Bool × List Bool
abbrev encLeaf := encProd encGraphData (encProd encBits encBits)
abbrev encLeaves := encList encLeaf

variable {m : ℕ}

def leaves : Formulation m → Finset (Fin m) → List Leaf
  | .leaf _ G Z, D => [(graph G,maskOf D,maskOf Z)]
  | .split A L R, D => leaves L (D ∩ A) ++ leaves R (D ∩ Aᶜ)

end ThinTrees.Runtime.TightSearch
