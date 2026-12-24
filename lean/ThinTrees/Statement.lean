module

public import Mathlib

@[expose] public section
/-!
# Cost-preserving globally thin trees and exact marginals

The target is the proposition CostAndMarginals at the end of this file.
It is the real, existential part of Theorem 1.1. The order of the
quantifiers makes the thinness constant independent of the graph and x.
-/

noncomputable section
namespace ThinTrees

abbrev EdgeVec (m : ℕ) := Fin m → ℝ

/-- Each edge has its own label, so parallel edges are allowed. The two
endpoints are ordered only to describe the edge. -/
structure Graph (n m : ℕ) where
  src : Fin m → Fin n
  dst : Fin m → Fin n

variable {n m : ℕ}

/-- A cut is a two-colouring of the vertices using both colours. -/
def NontrivialCut (s : Fin n → Bool) : Prop := ∃ i j, s i ≠ s j

def Graph.Cross (G : Graph n m) (s : Fin n → Bool) (e : Fin m) : Prop :=
  s (G.src e) ≠ s (G.dst e)

def Graph.cut (G : Graph n m) (s : Fin n → Bool) : Finset (Fin m) :=
  Finset.univ.filter fun e => s (G.src e) ≠ s (G.dst e)

def Graph.Connects (G : Graph n m) (T : Finset (Fin m)) : Prop :=
  ∀ s, NontrivialCut s → ∃ e ∈ T, G.Cross s e

/-- A spanning tree is an inclusion-minimal connected spanning edge set.
For each of its edges a cut witnesses that deleting the edge disconnects it. -/
def Graph.trees (G : Graph n m) : Set (Finset (Fin m)) :=
  {T | G.Connects T ∧ ∀ e ∈ T, ∃ s, G.Cross s e ∧ ∀ f ∈ T, G.Cross s f → f = e}

def incidence (T : Finset (Fin m)) : EdgeVec m :=
  fun e => if e ∈ T then 1 else 0

def cost (c y : EdgeVec m) : ℝ := ∑ e, c e * y e

def Graph.poly (G : Graph n m) : Set (EdgeVec m) :=
  convexHull ℝ (incidence '' G.trees)

/-- The two endpoints of every open chord meeting a face belong to it.
All faces of a finite polytope are closed. -/
structure ClosedFace (Q F : Set (EdgeVec m)) : Prop where
  sub : F ⊆ Q
  closed : IsClosed F
  convex : Convex ℝ F
  ends : ∀ ⦃u v : EdgeVec m⦄, u ∈ Q → v ∈ Q →
    ∀ ⦃a b : ℝ⦄, 0 < a → 0 < b → a + b = 1 →
      a • u + b • v ∈ F → u ∈ F ∧ v ∈ F

/-- Intersection of all closed faces containing x, with the ambient
polytope included explicitly. -/
def Graph.face (G : Graph n m) (x : EdgeVec m) : Set (EdgeVec m) :=
  {y | y ∈ G.poly ∧ ∀ F, ClosedFace G.poly F → x ∈ F → y ∈ F}

def Graph.Thin (G : Graph n m) (C : ℝ) (x : EdgeVec m) (T : Finset (Fin m)) : Prop :=
  ∀ s, NontrivialCut s →
    (∑ e ∈ G.cut s, incidence T e) ≤ C * (∑ e ∈ G.cut s, x e)

/-- Incidence vectors allowed in the support. Requiring membership in
the face is redundant for positive weights, and convenient for costs. -/
def Graph.good (G : Graph n m) (C : ℝ) (x : EdgeVec m) : Set (EdgeVec m) :=
  {y | ∃ T ∈ G.trees, y = incidence T ∧ y ∈ G.face x ∧ G.Thin C x T}

def CostRounding (G : Graph n m) (C : ℝ) (x : EdgeVec m) : Prop :=
  ∀ c : EdgeVec m, ∃ y ∈ G.good C x, cost c y ≤ cost c x

/-- The final equation gives the probability of inclusion of each edge,
since each support vector is the indicator of a spanning tree. -/
def ExactMarginals (G : Graph n m) (C : ℝ) (x : EdgeVec m) : Prop :=
  ∃ (s : Finset (EdgeVec m)) (w : EdgeVec m → ℝ),
    s.card ≤ max 1 m ∧
    (∀ y ∈ s, y ∈ G.good C x) ∧
    (∀ y ∈ s, 0 < w y) ∧
    (∑ y ∈ s, w y) = 1 ∧
    (∀ e, ∑ y ∈ s, w y * y e = x e)

/-- Main statement. Feasibility of x already implies connectivity. -/
def CostAndMarginals : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (n m : ℕ) (_ : 0 < n) (G : Graph n m) (x : EdgeVec m), x ∈ G.poly →
      CostRounding G C x ∧ ExactMarginals G C x

end ThinTrees
