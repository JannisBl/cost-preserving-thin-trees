module

public import ThinTrees.RuntimeMarginalOutput

@[expose] public section

/-! # A binary polynomial-time reduction from exact marginals to signed rounding

One signed rounding algorithm is used for every objective produced by the
rational ellipsoid. All objectives, trees, and final positive weights are
binary data. The output guarantee describes the trees and weights returned
by the same machine whose time is bounded.
-/

namespace ThinTrees.RuntimeMarginal
open Marginal DenseLP DenseLP.Binary DenseLP.MarginalRows
open ThinTrees.Runtime (Point encPoint encGraphData point RunsInPolyTime runs_iff)
open RuntimeEllipsoid (label)
open Turing.MultiTapeTM ComputableInPolyTime

abbrev SignedInput := Point × List ℚ
abbrev encSignedInput := encProd encPoint encVec

/-- Run the adaptive master first and form the marginal LP only from
the distinct trees actually returned by the signed rounder. -/
def distribution (P : Machine) (round : SignedInput → List Bool) (p : Point) : Output :=
  finish P p.2 (RuntimeEllipsoid.collect p.2 fun c => round (p,c))

/-- The returned support is explicitly encoded by membership vectors in
edge order. `Basic` includes positivity, normalization, all exact marginal
equations and affine independence. -/
def Correct {n m : ℕ} (G : Graph n m) (C : ℝ) (x : QVector m) (out : Output) : Prop :=
  ∃ z : Result m, Represents z out ∧ Basic x z.support z ∧
    z.support.card ≤ max 1 m ∧
    (∀ T ∈ z.support, T ∈ G.trees ∧ incidence T ∈ G.face (real x) ∧ G.Thin C (real x) T) ∧
    RationalMarginals G C (real x)

variable (P : Machine) {round : SignedInput → List Bool}

theorem distribution_time
    (hr : ComputableInPolyTime round encSignedInput encBits) :
    ComputableInPolyTime (distribution P round) encPoint encOutput := by
  have hx := snd encGraphData encVec
  exact finish_time P hx
    (RuntimeEllipsoid.collect_time (f := fun p c => round (p,c)) hx hr)

private theorem from_run
    {n m : ℕ} {G : Graph n m} {C : ℝ} {x : QVector m} {r : QVector m → Label m}
    {D : Ellipsoid} {A : List (Label m)} (hr : Rounds G C x r)
    (hA : Run D x r (limit D x) A) :
    Correct G C x (finish P (List.ofFn x) (A.map label)) := by
  have hs : ∀ T ∈ columns x A, incidence T ∈ G.good C (real x) := fun _ hT => hA.good hr hT
  obtain ⟨z,hb,hout⟩ := finish_spec P hA
  refine ⟨z,hout, ⟨Finset.Subset.refl _,hb.positive,hb.sum,hb.mean,hb.basic⟩,
    hb.size hs,?_,hb.marginals hs⟩
  intro T hT
  obtain ⟨U,hU,he,hf,ht⟩ := hs T (hb.sub hT)
  rw [incidence_injective he]
  exact ⟨hU,he ▸ hf,ht⟩

theorem distribution_spec
    {n m : ℕ} {G : Graph n m} {C : ℝ} {x : QVector m} {r : QVector m → Label m}
    (hr : Rounds G C x r) (h : ∀ c, round (point G x,List.ofFn c) = label (r c)) :
    Correct G C x (distribution P round (point G x)) := by
  change Correct G C x (finish P (List.ofFn x)
    (RuntimeEllipsoid.collect (List.ofFn x) fun c => round (point G x,c)))
  rw [RuntimeEllipsoid.collect_spec (round := fun c => round (point G x,c)) h]
  exact from_run P (D := checkedEllipsoid) hr (collect_correct checkedEllipsoid x r hr _ le_rfl)

/-- The signed machine supplies a valid tree for every signed binary
objective. There is no promise on its behavior on malformed inputs,
other than the polynomial bound. -/
def SignedCorrect (C : ℝ) (round : SignedInput → List Bool) : Prop :=
  ∀ {n m : ℕ}, 0 < n → ∀ (G : Graph n m) (x : QVector m), real x ∈ G.poly →
    ∃ r, Rounds G C x r ∧ ∀ c, round (point G x,List.ofFn c) = label (r c)

def MarginalCorrect (C : ℝ) (compute : Point → Output) : Prop :=
  ∀ {n m : ℕ}, 0 < n → ∀ (G : Graph n m) (x : QVector m), real x ∈ G.poly →
    Correct G C x (compute (point G x))

theorem signed_to_marginals
    {C : ℝ} (ht : RunsInPolyTime encSignedInput encBits round)
    (hr : SignedCorrect C round) :
    RunsInPolyTime encPoint encOutput (distribution P round) ∧
    MarginalCorrect C (distribution P round) := by
  refine ⟨runs_iff.mpr (distribution_time P (runs_iff.mp ht)),?_⟩
  intro n m hn G x hx
  obtain ⟨r,hgood,h⟩ := hr hn G x hx
  exact distribution_spec P hgood h

end ThinTrees.RuntimeMarginal
