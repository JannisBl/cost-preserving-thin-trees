module

public import ThinTrees.RuntimeAlgorithms
public import ThinTrees.RuntimeRender

@[expose] public section

/-! # Composing the rounding machines

The two remaining construction problems are stated in terms of
finite data. The face controller needs a proposal and the halving
controller needs the relaxation tables. The latter sees neither the
matroid nor the graph, just the ordered pairs and the rational data. -/

namespace ThinTrees.Runtime
open Turing.MultiTapeTM Marginal PrizeAlgorithm CostLP.IntegerCut.EK

variable {Cf : ℝ} {Λ : ℕ} (P : DenseLP.Machine) (U : UniformProgram)
  (S : Discrepancy.PolySigning)

/-- Exact machine conclusions, conditional on both data constructors. -/
def Controllers (Cf : ℝ) (Λ : ℕ) : Prop :=
  ∀ (gen : Face.Generator) (r : Halving.Render),
    Face.Fast gen → Face.Generates (Library.routines verifiedNumerical P) S gen →
    Halving.FastRender r → Halving.Matches r →
    let f := Face.run U S gen
    let p := PrizeSearch.run U f (PrizeIncrement.increments (Halving.run U P (Halving.render r)))
    Reduction.Verified (Cf := Cf) (Λ := Λ) U P f p

theorem controllers (D : Reduction.Components Cf Λ) (hcf : 0 < Cf) (hΛ : 1 ≤ Λ)
    (hl : Linked (Library.routines verifiedNumerical P) S D) : Controllers P U S Cf Λ := by
  intro gen r hf hg ht hc
  exact assemble P U S D hcf hΛ hl gen _ hf hg (Halving.run_time U P _ (Halving.render_time ht))
    (Halving.agreement U P _ D (fun m => (hl.1 m).2) (Halving.render_eq hc))

end ThinTrees.Runtime
