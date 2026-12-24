module

public import ThinTrees.Auxiliary
public import ThinTrees.MarkedData

@[expose] public section
/-! # Linking marked records to the refined graphs -/

noncomputable section
namespace ThinTrees

variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}

def kappa (t : ℕ) := ⌈(t:ℝ)^(1/3:ℝ)⌉₊
def tau (t : ℕ) := ⌈(t:ℝ)^(7/8:ℝ)⌉₊

def Pool.Marks (P : Pool T) {I : Type} [Fintype I]
    (M : Marked.Instance I (Fin P.q) (Fin (n+1))) : Prop :=
  ∃ r : I → P.Edge, (∀ i, M.color i = (r i).1) ∧
    (∀ e, (Finset.univ.filter (fun i => r i = e)).card ≤ 2) ∧
    (∀ i, (M.x i = G.src (P.label (r i)) ∧ M.y i = G.dst (P.label (r i))) ∨
          (M.y i = G.src (P.label (r i)) ∧ M.x i = G.dst (P.label (r i))))

def Pool.Tested (P : Pool T) : Prop :=
  ∀ {I : Type} [Fintype I] (M : Marked.Instance I (Fin P.q) (Fin (n+1))),
    P.Marks M → M.A = T.load → M.κ = (kappa t : ℝ) → M.PairTests ∧ M.BallTests 100

end ThinTrees
