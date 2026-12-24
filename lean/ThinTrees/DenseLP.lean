module

public import ThinTrees.CostTimeSolver

@[expose] public section
/-! # Standard matrix form for the exact primal-dual LP
Variables are unrestricted. Rows are upper bounds and the objective is
maximized. The real specification includes irrational comparison points.
-/

namespace ThinTrees.DenseLP
open Finset

variable {I J : Type}

def width (a : ℚ) := max a.num.natAbs.size a.den.size

def cast (x : J → ℚ) := fun j => (x j : ℝ)

def Feasible [Fintype J] (A : Matrix I J ℚ) (b : I → ℚ) (x : J → ℝ) :=
  ∀ i, (∑ j, (A i j:ℝ)*x j) ≤ (b i:ℝ)

def obj [Fintype J] (c : J → ℚ) (x : J → ℝ) := ∑ j, (c j:ℝ)*x j

structure Solver (f : ℕ → ℕ) where
  poly : Time.Poly f
  run {I J : Type} [Fintype I] [Fintype J] (A : Matrix I J ℚ)
    (b : I → ℚ) (c : J → ℚ) : (J → ℚ) × (I → ℚ)
  spec {I J : Type} [Fintype I] [Fintype J] (A : Matrix I J ℚ) (b : I → ℚ) (c : J → ℚ) :
    (∃ x, Feasible A b x) → (∃ M : ℝ, ∀ x, Feasible A b x → obj c x ≤ M) →
    let z := run A b c
    Feasible A b (cast z.1) ∧ (∀ i, 0 ≤ z.2 i) ∧ (∀ j, ∑ i, z.2 i * A i j = c j) ∧
      obj c (cast z.1) = obj b (cast z.2)
  width {I J : Type} [Fintype I] [Fintype J] (A : Matrix I J ℚ) (b : I → ℚ) (c : J → ℚ)
    (s : ℕ) :
    Fintype.card I ≤ s → Fintype.card J ≤ s → (∀ i j, DenseLP.width (A i j) ≤ s) →
    (∀ i, DenseLP.width (b i) ≤ s) → (∀ j, DenseLP.width (c j) ≤ s) →
    let z := run A b c
    (∀ j, DenseLP.width (z.1 j) ≤ f s) ∧ (∀ i, DenseLP.width (z.2 i) ≤ f s)

end ThinTrees.DenseLP
