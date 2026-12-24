module

public import specialized_le_solomon.Basic

@[expose] public section

/-! The potential is the infimum of the mass of connected covers at a
scale. Using an infimum lets each disjoint batch of contractions give
a lower bound on the same potential drop. -/
noncomputable section
namespace ThinTrees.LS
open Finset
open scoped Classical
variable {X : Type}

def Initial (P : Space X) (Y : Set X) (W : ℝ) : Prop :=
  ∀ T : ℝ, 0 < T →
    ∃ (I : Type) (s : Finset I) (c : I → Set X) (m : I → ℝ),
      s.Nonempty ∧ Linked s c ∧ (∀ i ∈ s, (c i).Nonempty) ∧
      (∀ i ∈ s, 0 ≤ m i ∧ m i ≤ T) ∧
      (∀ i ∈ s, P.Small (c i) (m i)) ∧ Y ⊆ cells s c ∧ (∑ i ∈ s, m i) ≤ W

def Tiny (P : Space X) (Y : Set X) : Prop := ∃ W, Initial P Y W

def costs (P : Space X) (Y : Set X) (L : ℝ) : Set ℝ :=
  {w | ∃ (I : Type) (s : Finset I) (c : I → Set X) (m : I → ℝ),
    s.Nonempty ∧ Linked s c ∧ (∀ i ∈ s, (c i).Nonempty) ∧
    (∀ i ∈ s, 4096*L ≤ m i ∧ m i ≤ 4*(4096*L)) ∧
    (∀ i ∈ s, P.Small (c i) (m i)) ∧ Y ⊆ cells s c ∧ (∑ i ∈ s, m i) = w}

def potential (P : Space X) (Y : Set X) (L : ℝ) : ℝ := sInf (costs P Y L)

/-- Intermediate estimates used for the dyadic summation. -/
structure ScaleProof : Prop where
  pot : ∀ {X : Type} {P : Space X} (Y : Set X) (W : ℝ), Initial P Y W →
    ∀ s : ℝ, 0 < s → 0 ≤ potential P Y s ∧ potential P Y s ≤ W + 4096*s
  step : ∀ {X E : Type} {P : Space X} (Y : Set X), Tiny P Y → ∀ (b : Band P E),
    (∀ e ∈ b.edges, b.a e ∈ Y ∧ b.b e ∈ Y) →
    (∑ e ∈ b.edges, b.w e) ≤ 10000000000 * (b.χ * (b.L / b.μ) + (b.L / b.μ)^2) *
      (potential P Y (b.μ/4096) - potential P Y b.L + 4097*b.L)

end ThinTrees.LS
