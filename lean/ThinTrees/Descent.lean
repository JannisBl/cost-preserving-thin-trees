module

public import ThinTrees.ClosureRates

@[expose] public section

/-! # Refining a family of quotients

A successful split replaces one site by exactly two. The outer site
keeps its rate. The strength and bit bounds for the inner site use the
explicit decrement. Neither child has to pass future tests yet.
-/

noncomputable section
namespace ThinTrees.Site
open Finset

variable {n m t : ℕ} {G : Graph (n+1) m} {P L R : Site n m}

def Stable (P : Site n m) (t : ℕ) : Prop :=
  ∀ U W, ¬ P.Test t (tau t) U W

structure Ready (G : Graph (n+1) m) (t : ℕ) (P : Site n m) : Prop where
  compat : P.Compatible G
  sparse : P.Sparse t
  strength : P.Strength (reserve t P.rank)
  actual : ∃ q, Rate n t P.rank q ∧ P.Strength q

structure Family (G : Graph (n+1) m) (t : ℕ) (P : Site n m) where
  Idx : Type
  [finite : Fintype Idx]
  site : Idx → Site n m
  ready : ∀ i, Ready G t (site i)
  rank : ∑ i, (site i).rank = P.rank
  balance : ∀ f, ∑ i, (site i).balance f = P.balance f
  subset : ∀ w : EdgeVec m, (∀ i, 0 ≤ w i) → ∑ i, (site i).load w ≤ P.load w
  glue : ∀ U : ∀ i, Finset (Fin (site i).ne), (∀ i, U i ∈ (site i).H.trees) →
    ∃ W ∈ P.H.trees, ∀ w : EdgeVec m, (∀ i, 0 ≤ w i) →
      P.expense W w ≤ ∑ i, (site i).expense (U i) w

attribute [instance] Family.finite

def leaf (h : Ready G t P) : Family G t P where
  Idx := Unit
  site _ := P
  ready _ := h
  rank := by simp
  balance _ := by simp
  subset _ _ := by simp
  glue U hu := ⟨U (),hu (),by simp⟩

def join (h : P.Split L R) (A : Family G t L) (B : Family G t R) : Family G t P where
  Idx := A.Idx ⊕ B.Idx
  site := Sum.elim A.site B.site
  ready := by rintro (i | i); exact A.ready i; exact B.ready i
  rank := by simpa [Fintype.sum_sum_type,A.rank,B.rank] using h.rank
  balance f := by simpa [Fintype.sum_sum_type,A.balance,B.balance] using h.balance f
  subset w hw := by
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
    exact (add_le_add (A.subset w hw) (B.subset w hw)).trans (h.subset w hw)
  glue U hu := by
    obtain ⟨a,ha,ha'⟩ := A.glue (fun i => U (.inl i)) (fun i => hu (.inl i))
    obtain ⟨b,hb,hb'⟩ := B.glue (fun i => U (.inr i)) (fun i => hu (.inr i))
    obtain ⟨c,hc,hc'⟩ := h.glue a ha b hb
    refine ⟨c,hc,fun w hw => ?_⟩
    rw [Fintype.sum_sum_type]
    exact (hc' w hw).trans (add_le_add (ha' w hw) (hb' w hw))

theorem Strength.mono {q p : ℝ} (hq : P.Strength q) (h : p ≤ q) : P.Strength p :=
  fun k part hp => (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg k)).trans (hq k part hp)

/-- The local operation from the density calculation. -/
structure CanSplit (G : Graph (n+1) m) (t : ℕ) : Prop where
  large : 200 * (tau t : ℝ) ≤ t
  step : ∀ (P : Site n m) (q : ℝ) (U W), P.Compatible G → Rate n t P.rank q →
    P.Strength q → P.Test t (tau t) U W →
    ∃ L R : Site n m, P.Split L R ∧ L.Compatible G ∧ R.Compatible G ∧
      L.Sparse t ∧ R.Sparse t ∧ L.Strength (q - splitLoss (tau t) U.card) ∧
      R.Strength q ∧ L.rank ≤ 2 * U.card ∧ 10 * L.rank ≤ 7 * P.rank

/-- The outer quotient keeps the exact rational rate. Only the inner
quotient subtracts the decrement from the refinement rule. -/
theorem descend (split : CanSplit G t) (P : Site n m) (ready : Ready G t P)
    {U W} (hw : P.Test t (tau t) U W) :
    ∃ D : Family G t P, Fintype.card D.Idx = 2 := by
  obtain ⟨q,hrate,hq⟩ := ready.actual
  obtain ⟨L,R,hlr,hl,hr,hsl,hsr,hql,hqr,h1,h2⟩ :=
    split.step P q U W ready.compat hrate hq hw
  have he := hlr.rank
  have ha := L.pos
  have hb := R.pos
  have hsize : U.card ≤ P.rank + 1 := by simpa using card_le_univ U
  have hL := hrate.inner ha hw.pos hsize h1 h2 split.large
  have hR := hrate.outer hb (by omega)
  let A := leaf (G := G) (t := t) (P := L)
    ⟨hl,hsl,hql.mono hL.lower,_,hL,hql⟩
  let B := leaf (G := G) (t := t) (P := R)
    ⟨hr,hsr,hqr.mono hR.lower,_,hR,hqr⟩
  exact ⟨join hlr A B, by change Fintype.card (Unit ⊕ Unit) = 2; decide⟩

end ThinTrees.Site
