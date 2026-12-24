module

public import ThinTrees.Auxiliary
public import ThinTrees.ProductRank
public import ThinTrees.ProgramHalving
public import ThinTrees.Prize
public import ThinTrees.Reduction
public import ThinTrees.Rational
public import ThinTrees.IntegerOracle
public import ThinTrees.TreePacking
public import ThinTrees.FormCenters
public import ThinTrees.FormTaylorBits
public import ThinTrees.MinorBits
public import ThinTrees.Responses
public import ThinTrees.Projection
public import ThinTrees.Integral
public import ThinTrees.Stopping
public import ThinTrees.FramePrecision
public import ThinTrees.MarginalAlgorithm
public import ThinTrees.Light
public import ThinTrees.AlgorithmicRoutine
public import ThinTrees.Closure
public import ThinTrees.ClosureRates
public import ThinTrees.GridSize
public import ThinTrees.CostConstruction
public import ThinTrees.FaceLimit
public import ThinTrees.RealPrize
public import ThinTrees.Uniform
public import ThinTrees.PrizeOracle
public import ThinTrees.RoundCount
public import ThinTrees.EJInput
public import ThinTrees.OptQueryBits
public import ThinTrees.Algorithmic
public import ThinTrees.Algorithms
public import ThinTrees.PrizeSolverWork
public import ThinTrees.BinaryAlgorithms
public import ThinTrees.SigningChoice
public import ThinTrees.DemandTime
public import ThinTrees.OptTimeGradient
public import ThinTrees.FormTimeSchedule
public import ThinTrees.RoundDriver
public import ThinTrees.ResponseMetric
public import ThinTrees.SigningTimeSitesCost
public import ThinTrees.SigningTimePrices
public import ThinTrees.KSVerified
public import specialized_le_solomon.Main

@[expose] public section

/-!
# Cost-preserving globally thin trees

The mathematical existence statements are collected in `manuscript`.
For the rational procedures see `algorithms_binary` and `BinaryRun`
in ThinTrees/BinaryAlgorithms.lean. They use explicit copies for
matroid partition, and bound the charges in the total input length.
The linked OpenAI signing machine supplies discrepancy and its runtime.
The proof of the specialized Le–Solomon estimate supplies the spanner
input to the halving argument.
-/

noncomputable section
namespace ThinTrees

/-- Lemma 2.1. Restart on a failed matrix test, then prune the final family. -/
theorem auxiliary_form : AuxiliaryForm :=
  auxiliary_of_responses treePacking
    (responses_of_centers treePacking (by norm_num) Form.centers)

/-- The face routine in the rational composition is obtained from the
same joint signing and stopping analysis as the real existence proof. -/
theorem rational_face :
    ∃ Cf : ℝ, 0 < Cf ∧ ∀ {n m : ℕ} (G : Graph n m), 0 < n → Nonempty (PrizeAlgorithm.FaceRoutine G Cf) :=
  FaceAlgorithm.routine treePacking (product_of_rank (rank_of_packing treePacking))
    (repack_of_form treePacking Discrepancy.rankOneSigning.ej auxiliary_form)

/-- Theorem 1.3 via the face decomposition, initial packing, simultaneous
discrepancy bound and iteration. -/
theorem face_preserving : FacePreservingTree :=
  face_of_rational_routines rational_face

namespace Midpoint.Program

/-- Lemma 3.3 with the specialized light-spanner proof linked. -/
theorem root_bound_verified :
    ∃ Λ₀ : ℕ, 1 ≤ Λ₀ ∧ ∀ Λ : ℕ, Λ₀ ≤ Λ →
      ∀ {V E G B : Type} [Fintype V] [Fintype E] [DecidableEq E]
        (P : Program V E G B) (ord : Chords.Data.Order V), P.RootSetup ord →
        P.C = Λ / P.ε^20 → ∀ σ, P.value σ Finset.univ ≤ P.ε^2 / 4 :=
  root_bound LS.lightSpanner.input

end Midpoint.Program

/-- Auxiliary prize bound with a spanning tree polytope point for the tour. -/
theorem prize_of_spanner (hf : FacePreservingTree) : PrizeForest :=
  prize_via_limit (prize_of_halving hf (halving_of_spanner LS.lightSpanner.input))

/-- The signed-cost reduction uses the dominated-vector specialization. -/
theorem dominated_prize : PrizeForest := prize_of_spanner face_preserving

/-- Theorem 1.1 and Corollary 1.2 with one common constant. -/
theorem cost_and_marginals : CostAndMarginals := by
  have hf := face_preserving
  exact costAndMarginals_of_rounding hf dominated_prize.half

/-- Simultaneous conclusions including the rational form of Corollary 1.2.
The cost and marginal constant is the one obtained by setting η = 1/2. -/
theorem manuscript :
    ∃ Cf K : ℝ, 0 < Cf ∧ 0 < K ∧ FaceTreeAt Cf ∧
      (∀ η : ℝ, 0 < η → η < 1 → PrizeAt η (K / η^20)) ∧
      let C := 2 * (Cf + K / (1/2)^20)
      ∀ {n m : ℕ}, 0 < n → ∀ (G : Graph n m) (x : EdgeVec m), x ∈ G.poly →
        CostRounding G C x ∧ ExactMarginals G C x ∧
          (RationalPoint x → RationalMarginals G C x) := by
  obtain ⟨Cf,hCf,hf⟩ := face_preserving
  obtain ⟨K,hK,hp⟩ := prize_of_spanner ⟨Cf,hCf,hf⟩
  refine ⟨Cf, K, hCf, hK, hf, hp, ?_⟩
  have hhalf : HalfPrizeAt (K / (1/2)^20) := by
    intro n m hn G x hx B hb hex d hd hdx hind p hpos
    obtain ⟨I,hi,hpr,hc⟩ := hp (1/2) (by norm_num) (by norm_num)
      hn G x hx B hb hex d hd hdx hind p hpos
    exact ⟨I,hi,by linarith,hc⟩
  intro C n m hn G x hx
  have hc := cost_of_rounding hf hhalf (by positivity) hn hx
  exact ⟨hc, (cost_iff_marginals G C x).mp hc, hc.rational_marginals⟩

open Marginal CostLP PrizeAlgorithm

/-- A single rational prize procedure for all positive accuracies below one,
with the independence-query bounds and the signed-cost specialization. -/
theorem rational_ingredients :
    ∃ (Cf : ℝ) (Λ : ℕ), ∃ hf : 0 < Cf, 1 ≤ Λ ∧ 0 < constant Cf Λ ∧
      0 < combined Cf Λ ∧ ∀ {n m : ℕ} (G : Graph n m) (hn : 0 < n),
        ∃ F : FaceRoutine G Cf, ∀ o : Oracles m, ∃ H : Half m Λ,
          H.queries = o.queries ∧ H.run = o.run ∧
          PrizeGuarantee G (constant Cf Λ) o (H.solve F) ∧
          ∀ (hl : 1 ≤ Λ) (L : CutRoutine m) (lp : PrimalDual)
            (D : Ellipsoid) (basic : BasicLP) (x : QVector m), real x ∈ G.poly →
              Guarantee G (combined Cf Λ) x D basic ((H.components F hn hf hl).oracle L lp x) := by
  obtain ⟨Cf,hf,hface⟩ := rational_face
  obtain ⟨Λ,hΛ,hp,hc,h⟩ := uniform_reduction LS.lightSpanner.input hf
  refine ⟨Cf,Λ,hf,hΛ,hp,hc,?_⟩
  intro n m G hn
  obtain ⟨F⟩ := hface G hn
  exact ⟨F,fun o => h G hn o F⟩

/-- Theorem 1.1 and Corollary 1.2 with one constant on both input domains.
The rational part states correctness and query bounds conditional on the
listed solver interfaces. It omits a total binary running-time bound. -/
theorem uniform_cost_and_marginals :
    ∃ C : ℝ, 0 < C ∧ ∀ {n m : ℕ} (G : Graph n m), 0 < n →
      (∀ x, x ∈ G.poly → CostRounding G C x ∧ ExactMarginals G C x ∧
        (RationalPoint x → RationalMarginals G C x)) ∧
      (Oracles m → CutRoutine m → PrimalDual → ∀ (D : Ellipsoid) (lp : BasicLP)
        (x : QVector m), real x ∈ G.poly → ∃ oracle, Guarantee G C x D lp oracle) := by
  obtain ⟨C,hC,hreal⟩ := cost_and_marginals
  obtain ⟨Cf,hCf,face⟩ := rational_face
  obtain ⟨C',_,hrat⟩ := rational_reduction LS.lightSpanner.input hCf
  refine ⟨max C C', hC.trans_le (le_max_left _ _), ?_⟩
  intro n m G hn
  constructor
  · intro x hx
    have hc := (hreal n m hn G x hx).1.weaken hx (le_max_left C C')
    exact ⟨hc, (cost_iff_marginals G _ x).mp hc, hc.rational_marginals⟩
  · intro o cut primal D lp x hx
    obtain ⟨F⟩ := face G hn
    obtain ⟨oracle,h⟩ := hrat G hn o F cut primal D lp x hx
    exact ⟨oracle,h.weaken hx (le_max_right _ _)⟩

end ThinTrees
