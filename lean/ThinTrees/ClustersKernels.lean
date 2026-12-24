module

public import ThinTrees.Essential

@[expose] public section

/-!
# Section 3, the constraints on each dyadic bin at the root

Only entries used in the density bound are required. The kernel variables
are shared by all endpoint subsets in a bin and chosen before the subset.
-/

noncomputable section
namespace ThinTrees.Chords.Data

variable {V E : Type*} (x : Data V E)

def β : ℝ := x.ε ^ 3 / (2048 * x.A)
def scale (l : ℝ) : ℝ := x.ε / (4 * x.A * l)

/-- Indexing by the two endpoint slots of each symbol keeps the principal
submatrix in the entropy inequality of size exactly twice the set size. -/
def endpoints (F : Finset E) : F × Bool → V :=
  fun (e, b) ↦ if b then x.left e else x.right e

/-- Equations (kernel), (score) and (entropy) at the empty assignment.
For a bin we need only a witness of overlap with the prize range. -/
structure Kernels [DecidableEq E] (p : E → ℝ) : Prop where
  usefulPrize (e : E) : e ∈ x.J → p e ≤ x.A * x.n e
  diameter (a b : V) : x.N a b ≤ 2
  bin (l : ℝ) : 0 < l → (∃ k : ℤ, l = (2 : ℝ) ^ k) →
    (∃ e : E, ∃ w : ℝ, l ≤ w ∧ w < 2*l ∧ p e / (2*x.A) ≤ w ∧ w ≤ 2) →
    ∃ (K : Matrix V V ℝ) (z : E → ℝ), K.PosSemidef ∧ (∀ i, K i i = 1) ∧
      (∀ i j, i ≠ j → 1 - K i j ≤ x.scale l * x.N i j) ∧
      (∀ e, x.scale l * p e ≤ x.ε →
        x.scale l * ((2 - x.ε / 2) * x.s e - x.n e) ≤ z e) ∧
      (∀ F : Finset E, ∑ e ∈ F, z e ^ 2 ≤
        16 * Real.log (1 + K.submatrix (x.endpoints F) (x.endpoints F)).det)

variable {x} [DecidableEq E] {p : E → ℝ}

lemma Kernels.restrict (hk : x.Kernels p) {J : Finset E} (hJ : J ⊆ x.J) :
    (x.restrict J).Kernels p :=
  ⟨fun e he ↦ hk.usefulPrize e (hJ he), hk.diameter, hk.bin⟩

end ThinTrees.Chords.Data
