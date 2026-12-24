module

public import ThinTrees.LightSpanner

@[expose] public section

/-! Specialization of Le–Solomon's cluster graphs (Definition 1.9).
The length relation includes virtual points on the spanning edges. -/
noncomputable section
namespace ThinTrees.LS
open Finset
open scoped Classical

structure Space (X : Type) where
  near : X → X → ℝ → Prop
  refl : ∀ x, near x x 0
  symm : ∀ {x y r}, near x y r → near y x r
  mono : ∀ {x y r t}, near x y r → r ≤ t → near x y t
  tri : ∀ {x y z r t}, near x y r → near y z t → near x z (r+t)
  nonneg : ∀ {x y r}, near x y r → 0 ≤ r

variable {X I E : Type}

def Space.Small (P : Space X) (S : Set X) (m : ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, P.near x y m

def touch (c : I → Set X) (i j : I) : Prop :=
  ∃ x, x ∈ c i ∧ x ∈ c j

def Linked (s : Finset I) (c : I → Set X) : Prop :=
  ∀ t ⊆ s, t.Nonempty → t ≠ s → ∃ i ∈ t, ∃ j ∈ s, j ∉ t ∧ touch c i j

def cells (s : Finset I) (c : I → Set X) : Set X :=
  {x | ∃ i ∈ s, x ∈ c i}

/-- One scale of the greedy construction. For each selected edge a test
function records the distance just before insertion. -/
structure Band (P : Space X) (E : Type) where
  L : ℝ
  μ : ℝ
  χ : ℝ
  pos : 0 < μ
  ratio : 64*μ ≤ L
  one : 1 ≤ χ
  edges : Finset E
  w : E → ℝ
  a : E → X
  b : E → X
  rank : E → ℕ
  g : E → X → ℝ
  wt : ∀ e ∈ edges, L ≤ w e ∧ w e < 2*L
  short : ∀ e ∈ edges, P.near (a e) (b e) (w e)
  gap : ∀ e ∈ edges, w e + 16*μ ≤ |g e (a e) - g e (b e)|
  lip : ∀ e ∈ edges, ∀ {x y r}, P.near x y r → r < L → |g e x - g e y| ≤ r
  before : ∀ e ∈ edges, ∀ f ∈ edges,
    w f < w e ∨ (w f = w e ∧ rank f < rank e) → |g e (a f) - g e (b f)| ≤ w f
  inj : Set.InjOn rank ↑edges
  sparse : ∀ (I : Type) (s : Finset I) (c : I → Set X),
    (∀ i ∈ s, P.Small (c i) (4*μ)) →
    ∀ F ⊆ edges, (∀ e ∈ F, a e ∈ cells s c ∧ b e ∈ cells s c) →
    (∑ e ∈ F, w e) ≤ χ * s.card * L

end ThinTrees.LS
