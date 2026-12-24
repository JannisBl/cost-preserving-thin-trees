module

public import ThinTrees.Statement

@[expose] public section
namespace ThinTrees

def OnGrid {m : ℕ} (k : ℕ) (x : EdgeVec m) : Prop :=
  ∀ e, ∃ a : ℕ, (k : ℝ) * x e = (a : ℝ)

def BinarySet {m : ℕ} (S : Set (EdgeVec m)) : Prop :=
  ∀ y ∈ S, ∀ e, y e = 0 ∨ y e = 1

end ThinTrees
