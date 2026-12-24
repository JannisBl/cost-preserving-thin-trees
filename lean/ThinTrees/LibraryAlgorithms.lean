module

public import ThinTrees.BinaryAlgorithms
public import ThinTrees.CheckedEllipsoid
public import ThinTrees.DenseBasicWidth
public import ThinTrees.DenseDemand
public import ThinTrees.DenseMarginal
public import ThinTrees.DensePrice
public import ThinTrees.EdmondsKarpRAM
public import ThinTrees.IntegerSFM
public import ThinTrees.OAIDense
public import ThinTrees.SFMOracles

@[expose] public section

/-! The same rational LP machine handles all three LP formats.
The cuts and both integer submodular minimizers have fixed implementations.
The terminal SDP and the entropy threshold tests are separate from the
unit-margin feasibility controller used to recover exact marginals. -/

noncomputable section
namespace ThinTrees
open Marginal CostLP PrizeAlgorithm PrizeAlgorithm.SolverWork
open MoveSearch.SFM (minimize minimizes queries queries_poly)

namespace Library

variable (N : ∀ m, NumericalOracles m)

def routines (M : DenseLP.Machine) : OptimizationRoutines where
  cuts := IntegerCut.edmondsKarp
  deletion := M.solver.deletion
  lpWidth := fun s => M.precision (2*s+2)
  pricedLP := M.solver.table
  ellipsoid := checkedEllipsoid
  basic := M.solver.marginal
  prize m := (N m).oracles minimize minimizes
  queries := queries
  poly := queries_poly
  calls m := (N m).rank minimize minimizes

/-- Only the numerical parts of the prize algorithms need a local
execution contract. The query plans and their bounds are fixed here. -/
def minimizer (r : Rates) (m : ℕ) :=
  (N m).minimization minimize minimizes queries_poly (r.withSFM queries_poly) rfl

structure Accounts (r : Rates) (m : ℕ) where
  ledger : Ledger m
  contract : ∀ {n Λ} {A : Half m Λ} {G : Graph n m} {w p η oracle b calls L},
    NumericalTrace A G w p η ((N m).oracles minimize minimizes) oracle b calls L →
      Contract (minimizer N r m) ledger b p η oracle L

def runtime {r : Rates} (a : ∀ m, Accounts N r m) (m : ℕ) :
    Runtime ((N m).oracles minimize minimizes) (r.withSFM queries_poly) :=
  ⟨minimizer N r m,(a m).ledger,(a m).contract⟩

def Conclusions (signing : Discrepancy.MatrixSigning) (P : MatroidPartition)
    {r : Rates} (work : ∀ m, Accounts N r m) (M : DenseLP.Machine) : Prop :=
  ∃ (Cf : ℝ) (Λ a d e : ℕ), 0 < Cf ∧ 1 ≤ Λ ∧ 0 < PrizeAlgorithm.constant Cf Λ ∧
    0 < combined Cf Λ ∧
    (P.routines (routines N M)).BinaryRuns signing (runtime N work) Cf Λ a d e ∧
    FaceTreeAt Cf ∧
    (∀ η : ℝ, 0 < η → η < 1 → PrizeAt η (PrizeAlgorithm.constant Cf Λ / η^20)) ∧
    ∀ {n m : ℕ}, 0 < n → ∀ (G : Graph n m) (x : EdgeVec m), x ∈ G.poly →
      CostRounding G (combined Cf Λ) x ∧ ExactMarginals G (combined Cf Λ) x ∧
        (RationalPoint x → RationalMarginals G (combined Cf Λ) x)

/-- The LP theorem supplies an actual RAM program and guarantees on its
execution. The uniform cut program computes exactly the same cut labels
as the Lean algorithm, including in case of ties. -/
theorem instantiate
    (lp : OAI.Optimization.LinearProgramming.StronglyPolynomialOptimization)
    (signing : Discrepancy.MatrixSigning) (ls : LightSpanner) (P : MatroidPartition)
    {r : Rates} (work : ∀ m, Accounts N r m) :
    Nonempty IntegerCut.EK.UniformProgram ∧
      ∃ M : DenseLP.Machine, Conclusions N signing P work M := by
  obtain ⟨M⟩ := DenseLP.machine_of_optimization lp
  exact ⟨IntegerCut.EK.uniform,M,algorithms_binary signing ls (routines N M) P (runtime N work)⟩

end Library
end ThinTrees
