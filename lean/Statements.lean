module

public import VerifiedLibraries

@[expose] public section

namespace ThinTrees.Paper

open Turing.MultiTapeTM ThinTrees.Runtime ThinTrees.RuntimeMarginal

/-- Theorem 1.1 (thm:cost). Cost-preserving globally thin trees. -/
theorem cost_preserving :
    ∃ (C : ℝ) (round : SignedInput → List Bool), 0 < C ∧
      RunsInPolyTime encSignedInput encBits round ∧ SignedCorrect C round ∧
      ∀ {n m : ℕ}, 0 < n → ∀ (G : Graph n m) (x : EdgeVec m), x ∈ G.poly →
        ∀ c : EdgeVec m, ∃ T ∈ G.trees, incidence T ∈ G.face x ∧
          G.Thin C x T ∧ cost c (incidence T) ≤ cost c x := by
  obtain ⟨C,round,_,hC,ht,hc,_,_,h⟩ := deterministic_cost_and_marginals
  refine ⟨C,round,hC,ht,hc,?_⟩
  intro n m hn G x hx c
  obtain ⟨y,⟨T,hT,rfl,hface,hthin⟩,hcost⟩ := (h hn G x hx).1 c
  exact ⟨T,hT,hface,hthin,hcost⟩

/-- Corollary 1.2 (cor:marginals). A common constant for rounding and exact marginals. -/
theorem exact_marginals :
    ∃ (C : ℝ) (round : SignedInput → List Bool) (weights : Point → RuntimeMarginal.Output),
      0 < C ∧ RunsInPolyTime encSignedInput encBits round ∧ SignedCorrect C round ∧
      RunsInPolyTime encPoint encOutput weights ∧ MarginalCorrect C weights ∧
      ∀ {n m : ℕ}, 0 < n → ∀ (G : Graph n m) (x : EdgeVec m), x ∈ G.poly →
        CostRounding G C x ∧
        (∃ (s : Finset (EdgeVec m)) (w : EdgeVec m → ℝ),
          s.card ≤ max 1 m ∧ (∀ y ∈ s, y ∈ G.good C x) ∧
          (∀ y ∈ s, 0 < w y) ∧ (∑ y ∈ s, w y) = 1 ∧
          (∀ e, ∑ y ∈ s, w y * y e = x e)) ∧
        (RationalPoint x → RationalMarginals G C x) :=
  deterministic_cost_and_marginals

/-- Theorem 1.3 (thm:face). Face-preserving globally thin tree. -/
theorem face_preserving :
    ∃ (Cf : ℝ) (f : Reduction.Face), 0 < Cf ∧
      (∀ {n m : ℕ}, 0 < n → ∀ (G : Graph n m) (x : EdgeVec m), x ∈ G.poly →
        ∃ T ∈ G.faceBases x, G.Thin Cf x T) ∧
      Reduction.FaceCorrect Cf f ∧ RunsInPolyTime encPoint encBits f :=
  deterministic_face

/-- Theorem 1.4 (thm:prize). Deterministic approximate prize preservation. -/
theorem prize_preserving :
    ∃ (K : ℝ) (a : ExecOracle.Test → ExecSearch.Job → List Bool),
      0 < K ∧ CutPrize.Specification K a ∧
      ExecOracle.Costed a ExecSearch.encJob encBits CutPrize.width ∧
      ∀ η : ℝ, 0 < η → η < 1 →
      ∀ {n m : ℕ}, 0 < n → ∀ (G : Graph n m) (x : EdgeVec m), G.UnitCuts x →
        ∀ B : Set (Finset (Fin m)), B.Nonempty → HasExchange B →
        x ∈ independencePoly B →
        ∀ p : EdgeVec m, (∀ e, 0 ≤ p e) →
          ∃ I ∈ independentSets B, (1 - η) * cost p x ≤ cost p (incidence I) ∧
            G.Thin (K / η^20) x I :=
  deterministic_prize

/-- Lemma 2.1 (lem:form). Auxiliary form and quotient trees in the face of the average. -/
theorem auxiliary_form :
    ∃ f : ExecAuxiliary.Average.Input → ExecAuxiliary.Output,
      RunsInPolyTime ExecAuxiliary.Average.encInput ExecAuxiliary.encOutput f ∧
      ExecAuxiliary.Average.Specification f :=
  ExecAuxiliary.Average.machine

/-- Lemma 2.2 (lem:frame). A frame with the internal rank bound at any requested precision. -/
theorem frame :
    ∃ f : ExecFrame.Input → ExecFrame.Output,
      RunsInPolyTime ExecFrame.encInput ExecFrame.encOutput f ∧ ExecFrame.Specification f :=
  ExecFrame.machine

/-- Lemma 2.3 (lem:marked). The prescribed quotient split or the marked-edge bound. -/
theorem marked_edges :
    ∃ (detect : MarkedRun.Input → MarkedRun.Answer) (splitter : MarkedRun.Context → List ExecSites.Cell),
      RunsInPolyTime MarkedRun.encInput MarkedRun.encAnswer detect ∧ MarkedRun.Specification detect ∧
      RunsInPolyTime MarkedRun.encContext ExecSites.encFamily splitter ∧ MarkedRun.Refines splitter :=
  MarkedRun.with_refinement

/-- Lemma 3.1 (lem:half). Real halving and a deterministic machine with the same cutoff. -/
theorem halving :
    ∃ (Λ₀ : ℕ) (M : DenseLP.Machine), 1 ≤ Λ₀ ∧
      (∀ Λ : ℕ, 1 ≤ Λ → HalvingAt Λ Λ₀) ∧ ExecAdaptive.Costed M ∧
      RunsInPolyTime ExecAdaptive.encRecord encBits (ExecAdaptive.run M) ∧
      ExecAdaptive.SpecificationAt M Λ₀ :=
  ExecAdaptive.machine_and_halving

/-- Lemma 3.2 (lem:midpoint). Terminal upper bound and midpoint inequality. -/
theorem midpoint :
    (∀ {V E G B : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
        (P : Midpoint.Program V E G B) (σ : E → ℝ) [Nonempty V],
        (∀ e, σ e = 1 ∨ σ e = -1) → (∑ e, P.p e) = 1 → 1 ≤ P.C →
        (∀ M : Matrix V V ℝ, Midpoint.Semi M → ∀ i j, M i j ≤ ∑ ij ∈ P.path, M ij.1 ij.2) →
        sInf (P.deletionCosts σ) ≤ P.value σ ∅) ∧
    (∀ {V E G B : Type*} (P : Midpoint.Program V E G B) [DecidableEq E]
        {σ σ₁ σ₂ : E → ℝ} {U T : Finset E} [Fintype E],
        Midpoint.Branch σ σ₁ σ₂ U T →
        (P.value σ₁ U + P.value σ₂ U) / 2 ≤ P.value σ (U ∪ T)) :=
  ⟨@Midpoint.Program.deletion_le_value, @Midpoint.Program.value_midpoint⟩

/-- Lemma 3.3 (lem:root). Value at the empty assignment. -/
theorem root_bound :
    ∃ Λ₀ : ℕ, 1 ≤ Λ₀ ∧ ∀ Λ : ℕ, Λ₀ ≤ Λ →
      ∀ {V E G B : Type} [Fintype V] [Fintype E] [DecidableEq E]
        (P : Midpoint.Program V E G B) (ord : Chords.Data.Order V), P.RootSetup ord →
        P.C = Λ / P.ε^20 → ∀ σ, P.value σ Finset.univ ≤ P.ε^2 / 4 :=
  Midpoint.Program.root_bound_verified

/-- Lemma 3.4 (lem:essential). Every alternate walk for a chord is long. -/
theorem essential_chords {V E : Type*} {x : Chords.Data V E} [Fintype E] {adj : V → V → Prop}
    (h : x.Feasible) {e : E} (he : e ∈ x.J) {len : ℝ}
    (P : x.Walk adj (fun g => e ≠ g) (x.left e) (x.right e) len) :
    (1 + x.κ / 20) * x.w e ≤ len :=
  h.essential he P

/-- Lemma 3.5 (lem:clusters). Chord count in a dyadic length bin. -/
theorem cluster_bound {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
    {x : Chords.Data V E} {p : E → ℝ} {F : Finset E} {l : ℝ}
    (h : x.Feasible) (hK : x.Kernels p) (hF : F ⊆ x.J)
    (hl : 0 < l) (hdy : ∃ k : ℤ, l = (2 : ℝ)^k)
    (hbin : ∀ e ∈ F, l ≤ x.w e ∧ x.w e < 2*l)
    {r : ℕ} (hr : 1 ≤ r) (rep : Fin r → V) {adj : V → V → Prop}
    (hcover : ∀ e ∈ F, ∀ a ∈ [x.left e, x.right e], ∃ i len,
      x.Walk adj (fun _ => True) a (rep i) len ∧ len ≤ x.β * l) :
    (F.card : ℝ) ≤ 245760 * (x.ε ^ 8)⁻¹ * Real.log (2 / x.ε) * r :=
  h.clusters hK hF hl hdy hbin hr rep hcover

/-- Lemma 3.6 (lem:opt). Approximation of the program value to a given precision. -/
theorem approximate_value :
    ∃ f : ExecPrize.BitTask → ℚ, RunsInPolyTime ExecPrize.encBitTask encRat f ∧
      ExecPrize.ValueSpec f :=
  ExecPrize.opt_machine

end ThinTrees.Paper
