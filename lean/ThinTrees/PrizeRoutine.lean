module

public import ThinTrees.MoveRank
public import ThinTrees.Halving
public import ThinTrees.MarginalOracle

@[expose] public section

/-! # Rational interface for the odd multiplicities in Section 3.5

The plan interacts with the supplied matroid only by asking independence
queries. The bound on queries to the integer minimizer depends on the
new denominator k. An unsuccessful guess affects only the prize estimate.
-/

namespace ThinTrees.PrizeAlgorithm
open Marginal MoveSearch

structure Half (m Λ₀ : ℕ) where
  queries : ℕ → ℕ
  run : (Λ k : ℕ) → (Fin m → ℕ) → Label m → List (Ends m) → QVector m → ℚ →
    IndependencePlan m (Label m)
  spec : ∀ {Λ k : ℕ} {a : Fin m → ℕ} {O : Label m} {l : List (Ends m)} {p : QVector m}
      {ε : ℚ} {B : Set (Label m)} {oracle : Label m → Bool},
    Correct B oracle → B.Nonempty → HasExchange B → 1 ≤ Λ → 0 < k →
    O.Nonempty → fits B (2*k) (counts a ∅ O) → ListsPairs O l →
    (∀ i, 0 ≤ (p i:ℝ)) → (∀ i ∈ O, 0 < (p i:ℝ)) → (0:ℝ) < ε → (ε:ℝ) ≤ 1/16 →
    let plan := run Λ k a O l p ε
    let J := plan.run oracle
    plan.cost oracle ≤ 2*O.card^3*(queries k + 1)*m ∧
    ∃ R ⊆ O, afterRounding B k a R ∧ J ⊆ R ∧
      (Λ₀ ≤ Λ → (1/2-(ε:ℝ))*cost (real p) (incidence O) ≤ cost (real p) (incidence J)) ∧
      HalfCuts l O J ε (Λ/(ε:ℝ)^20)

end ThinTrees.PrizeAlgorithm
