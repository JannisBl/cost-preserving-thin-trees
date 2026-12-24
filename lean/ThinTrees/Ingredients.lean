module

public import ThinTrees.Refinement

@[expose] public section
/-! The two uniform rounding results used in the manuscript's reduction.
These are propositions. Declaring them here does not assume either one. -/

noncomputable section
namespace ThinTrees

/-- Section 2. The cut bound and face condition hold for the same tree. -/
def FaceTreeAt (Cf : ℝ) : Prop :=
  ∀ {n m : ℕ}, 0 < n → ∀ (G : Graph n m) (z : EdgeVec m), z ∈ G.poly →
    ∃ T ∈ G.faceBases z, G.Thin Cf z T

/-- Section 3, specialized only in the choice of the accuracy parameter.
A nonempty family of finite sets satisfying basis exchange describes a
matroid, including possible loops. The two vectors x and d may differ. -/
def HalfPrizeAt (Cp : ℝ) : Prop :=
  ∀ {n m : ℕ}, 0 < n → ∀ (G : Graph n m) (x : EdgeVec m), x ∈ G.poly →
    ∀ B : Set (Finset (Fin m)), B.Nonempty → HasExchange B →
    ∀ d : EdgeVec m, (∀ e, 0 ≤ d e) → (∀ e, d e ≤ x e) → d ∈ independencePoly B →
    ∀ p : EdgeVec m, (∀ e, 0 ≤ p e) →
      ∃ I ∈ independentSets B, cost p d ≤ 2 * cost p (incidence I) ∧ G.Thin Cp x I

def FacePreservingTree : Prop := ∃ Cf : ℝ, 0 < Cf ∧ FaceTreeAt Cf

def HalfPrizeForest : Prop := ∃ Cp : ℝ, 0 < Cp ∧ HalfPrizeAt Cp

end ThinTrees
