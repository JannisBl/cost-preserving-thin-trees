module

public import ThinTrees
public import specialized_le_solomon.SourceOracle
public import ThinTrees.LibraryAlgorithms
public import ThinTrees.LibraryFace
public import ThinTrees.Partition
public import ThinTrees.SFMSize
public import ThinTrees.DenseBasicWork
public import ThinTrees.LibraryQueries
public import ThinTrees.LibraryNumerical
public import ThinTrees.TerminalSize
public import ThinTrees.LibrarySize
public import ThinTrees.EllipsoidTrace
public import ThinTrees.LibraryControllers
public import ThinTrees.RuntimeControllers
public import ThinTrees.ExecMachines
public import ThinTrees.CutPrize
public import ThinTrees.ExecAuxiliaryAverage
public import ThinTrees.ExecAdaptiveLibrary
public import ThinTrees.ExecFrameLibrary
public import ThinTrees.ExecMarkedSplit
public import ThinTrees.ExecOptLibrary
public import OAI.Optimization.LinearProgramming.Optimization

@[expose] public section

/-! Entry point with the external solver libraries linked.

Start at deterministic_algorithms for the manuscript results, including
the deterministic multitape bounds. The proofs use `Discrepancy.verifiedSigning`
and `LS.lightSpanner`. The query and ledger estimates
below are separate analyses of the subroutines. -/

open ThinTrees.Discrepancy (verifiedSigning)

namespace ThinTrees
open Marginal CostLP PrizeAlgorithm PrizeAlgorithm.SolverWork

/-- No extra solver or work hypotheses are needed for the face routine.
The bound counts the charged operations and explicitly generated copies. -/
theorem face_with_libraries :
    ∃ M : DenseLP.Machine, Library.FaceResults verifiedSigning.matrixSigning M := by
  obtain ⟨M⟩ := DenseLP.machine_of_optimization
    OAI.Optimization.LinearProgramming.strongly_polynomial_optimization
  exact ⟨M, Library.faceResults verifiedSigning.matrixSigning M⟩

/-- All four routines with fixed solvers, the same constants as the
real conclusions, and a uniform binary-length bound on charged work
and oracle queries. Internal solver calls have their own cost models. -/
theorem algorithms_with_libraries :
    Nonempty IntegerCut.EK.UniformProgram ∧
    ∃ M : DenseLP.Machine,
      let R := MatroidPartition.verified.routines (Library.routines verifiedNumerical M)
      ∃ (Cf : ℝ) (Λ e : ℕ), 0 < Cf ∧ 1 ≤ Λ ∧ 0 < PrizeAlgorithm.constant Cf Λ ∧
        0 < combined Cf Λ ∧ R.QueryRuns verifiedSigning.matrixSigning Cf Λ e ∧ FaceTreeAt Cf ∧
        (∀ η : ℝ, 0 < η → η < 1 → PrizeAt η (PrizeAlgorithm.constant Cf Λ / η^20)) ∧
        ∀ {n m : ℕ}, 0 < n → ∀ (G : Graph n m) (x : EdgeVec m), x ∈ G.poly →
          CostRounding G (combined Cf Λ) x ∧ ExactMarginals G (combined Cf Λ) x ∧
            (RationalPoint x → RationalMarginals G (combined Cf Λ) x) := by
  obtain ⟨M⟩ := DenseLP.machine_of_optimization
    OAI.Optimization.LinearProgramming.strongly_polynomial_optimization
  let R := MatroidPartition.verified.routines (Library.routines verifiedNumerical M)
  obtain ⟨_,hf,hp,Cf,Λ,s,d,hCf,hΛ,hpr,hc,hr,hrest⟩ := algorithms verifiedSigning.matrixSigning LS.lightSpanner R
  obtain ⟨e,he⟩ := R.queries_binary verifiedSigning.matrixSigning hr hf hp
  exact ⟨IntegerCut.EK.uniform,M,Cf,Λ,e,hCf,hΛ,hpr,hc,he,hrest⟩

/-- The stronger numerical accounting theorem still requires verification
of the charges attached to the midpoint computations. -/
theorem algorithms_with_ledger
    {r : Rates} (work : ∀ m, Library.Accounts verifiedNumerical r m) :
    Nonempty IntegerCut.EK.UniformProgram ∧
      ∃ M : DenseLP.Machine, Library.Conclusions verifiedNumerical
        verifiedSigning.matrixSigning MatroidPartition.verified work M :=
  Library.instantiate _ OAI.Optimization.LinearProgramming.strongly_polynomial_optimization
    verifiedSigning.matrixSigning LS.lightSpanner MatroidPartition.verified work

end ThinTrees

namespace ThinTrees
open Turing.MultiTapeTM Marginal CostLP PrizeAlgorithm
open ThinTrees.Runtime RuntimeMarginal

/-- This auxiliary accounting theorem uses the verified signing machine
and the specialized Le–Solomon estimate. The component and signed outputs below are
the ones used by the marginal machine. Controllers states precisely
what is proved given the two remaining data constructors. -/
theorem algorithms_with_machine_bounds :
    ∃ (P : DenseLP.Machine) (U : IntegerCut.EK.UniformProgram),
      let R := Library.routines verifiedNumerical P
      Machines P U verifiedSigning ∧ verifiedSigning.CertifiedCalls R ∧
      ∃ (Cf : ℝ) (Λ e : ℕ) (D : Reduction.Components Cf Λ),
        0 < Cf ∧ 1 ≤ Λ ∧ 0 < combined Cf Λ ∧
        R.QueryRuns verifiedSigning.matrixSigning Cf Λ e ∧ Linked R verifiedSigning D ∧
        Controllers P U verifiedSigning Cf Λ ∧
        SignedCorrect (combined Cf Λ) (D.round U P) ∧
        MarginalCorrect (combined Cf Λ) (D.weights U P) ∧
        (RunsInPolyTime encPoint encBits D.face →
         RunsInPolyTime encSignedInput encBits (D.prize U) →
         RunsInPolyTime encSignedInput encBits (D.round U P) ∧
         RunsInPolyTime encPoint encOutput (D.weights U P)) := by
  obtain ⟨P⟩ := DenseLP.machine_of_optimization
    OAI.Optimization.LinearProgramming.strongly_polynomial_optimization
  obtain ⟨U⟩ := IntegerCut.EK.uniform
  let R := Library.routines verifiedNumerical P
  obtain ⟨_,hf,hp,Cf,Λ,s,d,hCf,hΛ,_,hc,hr,_⟩ := algorithms verifiedSigning.matrixSigning LS.lightSpanner R
  obtain ⟨e,he⟩ := R.queries_binary verifiedSigning.matrixSigning hr hf hp
  obtain ⟨D,hl⟩ := linked_of_runs hr
  obtain ⟨hs,hm⟩ := D.outputs U P hCf hΛ
  exact ⟨P,U,machines P U verifiedSigning,verifiedSigning.certifiedCalls R,Cf,Λ,e,D,
    hCf,hΛ,hc,he,hl,controllers P U verifiedSigning D hCf hΛ hl,hs,hm,D.times U P⟩

end ThinTrees

namespace ThinTrees
open Turing.MultiTapeTM Marginal CostLP PrizeAlgorithm
open ThinTrees.Runtime RuntimeMarginal

/-- A modular reduction from a single deterministic
algorithm on every rational point of a spanning tree polytope. No
numerical oracle or coefficient-table constructor is an input. -/
theorem from_face_machine :
    ∃ (M : DenseLP.Machine) (U : IntegerCut.EK.UniformProgram) (Λ : ℕ),
      1 ≤ Λ ∧ ∀ {Cf : ℝ} {f : Reduction.Face}, 0 < Cf →
        Reduction.FaceCorrect Cf f → RunsInPolyTime encPoint encBits f →
        Reduction.Verified (Cf := Cf) (Λ := Λ) U M f (ExecPrize.search U M f) := by
  obtain ⟨M⟩ := DenseLP.machine_of_optimization
    OAI.Optimization.LinearProgramming.strongly_polynomial_optimization
  obtain ⟨U⟩ := IntegerCut.EK.uniform
  exact ⟨M,U,ExecPrize.reduction U M LS.lightSpanner⟩

end ThinTrees

namespace ThinTrees
open Turing.MultiTapeTM Marginal CostLP PrizeAlgorithm
open ThinTrees.Runtime RuntimeMarginal

/-- Section 2, including the deterministic bit bound, independently
of the spanner theorem. This declaration has no hypotheses. -/
theorem deterministic_face :
    ∃ (Cf : ℝ) (f : Reduction.Face), 0 < Cf ∧ FaceTreeAt Cf ∧
      Reduction.FaceCorrect Cf f ∧ RunsInPolyTime encPoint encBits f := by
  obtain ⟨P⟩ := DenseLP.machine_of_optimization
    OAI.Optimization.LinearProgramming.strongly_polynomial_optimization
  obtain ⟨U⟩ := IntegerCut.EK.uniform
  obtain ⟨Cf,hCf,ht,hf⟩ := faceTree_spec P U verifiedSigning
  exact ⟨Cf,faceTree P U verifiedSigning,hCf,ExecPrize.face_real hf,hf,ht⟩

/-- The signed-cost reduction with deterministic runtimes. All three ordinary
machines act on binary input. The general prize algorithm has a
multitape controller with one bit of oracle reply per independence
query and unary allowance for reciprocal accuracy. The same face
machine and the specialization of this prize algorithm at 1/2 are
used in the signed algorithm, including its adaptive marginal calls.
The constants also apply to the limiting real statements. -/
theorem deterministic_algorithms :
    ∃ (P : DenseLP.Machine) (U : IntegerCut.EK.UniformProgram) (Cf : ℝ) (Λ : ℕ),
      0 < Cf ∧ 1 ≤ Λ ∧ ExecPrize.Guarantees U P Cf Λ (faceTree P U verifiedSigning) ∧
      ExecPrize.Conclusions Cf Λ := by
  obtain ⟨P⟩ := DenseLP.machine_of_optimization
    OAI.Optimization.LinearProgramming.strongly_polynomial_optimization
  obtain ⟨U⟩ := IntegerCut.EK.uniform
  exact ⟨P,U,end_to_end P U verifiedSigning LS.lightSpanner⟩

/-- The signed-cost theorem and marginal corollary in isolation. -/
theorem deterministic_cost_and_marginals :
    ∃ (C : ℝ) (round : SignedInput → List Bool) (weights : Point → RuntimeMarginal.Output),
      0 < C ∧ RunsInPolyTime encSignedInput encBits round ∧ SignedCorrect C round ∧
      RunsInPolyTime encPoint encOutput weights ∧ MarginalCorrect C weights ∧
      ∀ {n m : ℕ}, 0 < n → ∀ (G : Graph n m) (x : EdgeVec m), x ∈ G.poly →
        CostRounding G C x ∧ ExactMarginals G C x ∧
          (RationalPoint x → RationalMarginals G C x) := by
  obtain ⟨P,U,Cf,Λ,_,_,h,hr⟩ := deterministic_algorithms
  exact ⟨combined Cf Λ,_,_,h.cost_pos,h.algorithms.cost_time,h.algorithms.cost,
    h.algorithms.exact_time,h.algorithms.exact,hr.cost_and_marginals⟩

end ThinTrees
