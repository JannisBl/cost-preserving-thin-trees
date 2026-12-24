module

public import ThinTrees.RootProgram

@[expose] public section

/-! # Light-spanner estimate proved in specialized_le_solomon/Main.lean

Le and Solomon, *A unified framework for light spanners*, Definition 1.9
and Theorem 1.10(2), https://arxiv.org/pdf/2008.10582. We state the
existence conclusion in the case where the sparse spanner oracle keeps
all distinct source edges. This gives stretch one in every oracle call.
The bound below requires the oracle weight estimate even for clusters
of small diameter in the full graph. A connected spanning subgraph is
used to upper bound the weight of a minimum spanning tree.
-/

noncomputable section
namespace ThinTrees
open Finset
open scoped Classical

namespace Light

structure Network (V E : Type) where
  vertices : Finset V
  edges : Finset E
  src : E → V
  dst : E → V
  weight : E → ℝ

namespace Network
variable {V E : Type} (G : Network V E)

def joins (e : E) (u v : V) :=
  (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u)

inductive Route (F : Finset E) : V → V → ℝ → Prop where
  | nil (v : V) : Route F v v 0
  | cons {e : E} {u v w : V} {r : ℝ} (he : e ∈ F) (h : G.joins e u v)
      (rest : Route F v w r) : Route F u w (G.weight e + r)

structure Simple : Prop where
  ends : ∀ e ∈ G.edges, G.src e ∈ G.vertices ∧ G.dst e ∈ G.vertices
  positive : ∀ e ∈ G.edges, 0 < G.weight e
  loopless : ∀ e ∈ G.edges, G.src e ≠ G.dst e
  unique : ∀ e ∈ G.edges, ∀ f ∈ G.edges, G.joins e (G.src f) (G.dst f) → e = f

def Spanning (B : Finset E) :=
  B ⊆ G.edges ∧ ∀ u ∈ G.vertices, ∀ v ∈ G.vertices, ∃ r, G.Route B u v r

/-- In a cluster query, each source endpoint is assigned to a cluster.
The diameter condition is witnessed by actual graph walks. -/
def Sources (δ χ : ℝ) : Prop :=
  ∀ L : ℝ, 0 < L → ∀ r : ℕ, 1 ≤ r → ∀ C : Fin r → Set V,
    (∀ i, ∀ u ∈ C i, ∀ v ∈ C i, ∃ s, G.Route G.edges u v s ∧ s ≤ δ * L) →
    ∀ F ⊆ G.edges, (∀ e ∈ F, L ≤ G.weight e ∧ G.weight e < 2*L) →
    (∀ e ∈ F, (∃ i, G.src e ∈ C i) ∧ (∃ j, G.dst e ∈ C j)) →
    (∑ e ∈ F, G.weight e) ≤ χ * r * L

variable {G} {F : Finset E} {u v w : V} {r s : ℝ}

theorem Route.append (h : G.Route F u v r) (h' : G.Route F v w s) :
    G.Route F u w (r+s) := by
  induction h with
  | nil => simpa
  | cons he hj _ ih => rw [add_assoc]; exact .cons he hj (ih h')

theorem Route.reverse (h : G.Route F u v r) : G.Route F v u r := by
  induction h with
  | nil => exact .nil _
  | @cons e u v w r he hj _ ih =>
    have h' : G.Route F v u (G.weight e) := by
      simpa using (Route.cons he (show G.joins e v u from Or.symm hj) (Route.nil u))
    rw [add_comm]
    exact ih.append h'

theorem Route.lower {ξ : ℝ} (h : G.Route F u v r) (hw : ∀ e ∈ F, ξ ≤ G.weight e)
    (hξ : 0 < ξ) : 0 ≤ r ∧ (u ≠ v → ξ ≤ r) := by
  induction h with
  | nil => simp
  | cons he _ _ ih =>
    have hle := (hw _ he).trans (le_add_of_nonneg_right ih.1)
    exact ⟨hξ.le.trans hle,fun _ => hle⟩

end Network
end Light

/-- The cited light-spanner input at accuracy ζ and stretch parameter 1+ζ.
The same absolute D can dominate the cluster diameter, stretch, lightness,
and inverse accuracy cutoff constants. -/
def LightSpanner : Prop :=
  ∃ (D : ℝ) (d : ℕ), 1 ≤ D ∧ ∀ (V E : Type) (G : Light.Network V E),
    G.Simple → ∀ B, G.Spanning B → ∀ (ζ χ : ℝ), 0 < ζ → D * ζ < 1/2 → 1 ≤ χ →
    G.Sources (D * ζ) χ → ∃ F ⊆ G.edges,
      (∑ e ∈ F, G.weight e) ≤ Chords.Data.lightness D d χ ζ * ∑ e ∈ B, G.weight e ∧
        ∀ e ∈ G.edges, ∃ s, G.Route F (G.src e) (G.dst e) s ∧ s ≤ (1+D*ζ) * G.weight e

end ThinTrees
