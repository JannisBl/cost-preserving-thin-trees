module

public import ThinTrees.Trim
public import ThinTrees.ProductRank

@[expose] public section

/-! # Sites and original records of one quotient, Section 2.3 -/

noncomputable section
namespace ThinTrees
open Finset

variable {n m t : ℕ}

/-- A quotient, with the original endpoints of all its records. -/
structure Site (n m : ℕ) where
  rank : ℕ
  ne : ℕ
  H : Graph (rank+1) ne
  label : Fin ne → Fin m
  bag : Fin (rank+1) → Finset (Fin (n+1))
  pos : 0 < rank
  nonempty : ∀ i, (bag i).Nonempty
  disjoint : ∀ i j, i ≠ j → Disjoint (bag i) (bag j)
  proper : ∀ e, H.src e ≠ H.dst e

namespace Site
variable (P : Site n m)

def Compatible (G : Graph (n+1) m) : Prop :=
  ∀ e, G.src (P.label e) ∈ P.bag (P.H.src e) ∧ G.dst (P.label e) ∈ P.bag (P.H.dst e)

def Strength (q : ℝ) : Prop :=
  ∀ k (part : Fin (P.rank+1) → Fin (k+1)), Function.Surjective part →
    q * k ≤ ((P.H.crossing part).card : ℝ)

def Sparse (t : ℕ) : Prop :=
  ∀ Y : Finset (Fin (P.rank+1)), (P.H.inside Y).card ≤ t * (Y.card - 1)

def full := univ.biUnion P.bag

def balance (f : Finset (Fin (n+1)) → ℝ) := (∑ i, f (P.bag i)) - f P.full

def load (w : EdgeVec m) := ∑ e, w (P.label e)

def expense (T : Finset (Fin P.ne)) (w : EdgeVec m) := ∑ e ∈ T, w (P.label e)

def between (U W : Finset (Fin (P.rank+1))) :=
  univ.filter fun e ↦ (P.H.src e ∈ U ∧ P.H.dst e ∈ W) ∨
    (P.H.src e ∈ W ∧ P.H.dst e ∈ U)

def splitLoss (τ : ℝ) (s : ℕ) : ℝ := 2*τ / ⌈(s:ℝ)^(1/4:ℝ)⌉₊

structure Test (t : ℕ) (τ : ℝ) (U W : Finset (Fin (P.rank+1))) : Prop where
  apart : Disjoint U W
  pos : 1 ≤ U.card
  le : U.card ≤ W.card
  bound : ((P.between U W).card : ℝ) + (t : ℝ) * ((U ∪ W)ᶜ.card - 1 : ℕ) <
    τ * U.card / ⌈(U.card : ℝ)^(1/4:ℝ)⌉₊

structure Split (L R : Site n m) : Prop where
  rank : L.rank + R.rank = P.rank
  balance : ∀ f, L.balance f + R.balance f = P.balance f
  subset : ∀ w : EdgeVec m, (∀ i, 0 ≤ w i) → L.load w + R.load w ≤ P.load w
  glue : ∀ A ∈ L.H.trees, ∀ B ∈ R.H.trees, ∃ C ∈ P.H.trees,
    ∀ w : EdgeVec m, (∀ i, 0 ≤ w i) → P.expense C w ≤ L.expense A w + R.expense B w

end Site
end ThinTrees
