module

public import ThinTrees.SharedMinimizer
public import ThinTrees.SigningInterface

@[expose] public section

/-! # Rational algorithms and the limiting statements with common constants

The mathematical inputs are the algorithmic rank-one signing theorem
and the light-spanner theorem. The standard optimization primitives
are parameters. Bounds refer to the recorded oracle executions and to
the arithmetic and inspection schedules in the constituent modules.
-/

noncomputable section
namespace ThinTrees
open Marginal CostLP PrizeAlgorithm FaceAlgorithm

/-- Fix the standard optimization procedures before any instance.
The two LP interfaces use different input and output formats. -/
structure OptimizationRoutines where
  cuts : IntegerCut.Solver
  deletion : Site.Demand.Table.BasicSolver
  lpWidth : ℕ → ℕ
  pricedLP : TableSolver lpWidth
  ellipsoid : Ellipsoid
  basic : BasicLP
  prize : ∀ m, Oracles m
  queries : ℕ → ℕ
  poly : Time.Poly queries
  calls : ∀ m, RankQueries (prize m) queries
  /-- Use the manuscript's matroid partition procedure when supplied.
  The integer minimizer suffices to implement this primitive as well. -/
  partition : ∀ N d r c : ℕ, d ≤ N*N → r ≤ N → c ≤ 2*N*N+1 →
    Option (PackingAlgorithm.Partition d r c (packingBudget queries N)) :=
      fun _ _ _ _ _ _ _ => none

namespace OptimizationRoutines
variable (R : OptimizationRoutines) (signing : Discrepancy.MatrixSigning)

abbrev rankBudget := packingBudget R.queries
abbrev proposalBudget := Refined.Proposal.bound R.rankBudget
abbrev faceBudget := expandedFaceBound R.rankBudget R.proposalBudget
abbrev prizeBudget := expandedIngredientBound R.queries R.rankBudget R.proposalBudget

def helpers : Solvers R.rankBudget :=
  ⟨signing.signer, fun N d r c hd hr hc =>
    { rankAt R.prize R.calls R.poly N d r c hd hr hc with
      partition := R.partition N d r c hd hr hc }⟩

def procedures {n m} (G : Graph (n+1) m) :=
  guardedFace R.cuts (R.helpers signing) R.deletion G

def proposalCost {n m} (G : Graph (n+1) m) :=
  Refined.Proposal.cost R.cuts (R.helpers signing) R.deletion G

/-- Neither the LPs nor the choice of signs depend on an existentially
chosen successful run. The same functions serve all graphs of a given
size, all costs, and every adaptive sequence of master queries. -/
def Runs (Cf : ℝ) (Λ s d : ℕ) : Prop :=
  ∀ m, ∃ A : Half m Λ, A.queries = (R.prize m).queries ∧ A.run = (R.prize m).run ∧
    ∀ {n} (G : Graph (n+1) m), ∃ F : FaceRoutine G Cf,
      BoundedRun A F (R.procedures signing G) (R.proposalCost signing G)
        R.cuts R.pricedLP R.ellipsoid R.basic (R.prize m) R.queries s d

end OptimizationRoutines

/-- Sections 1–3. The four oracle bounds have fixed exponents chosen
before the graph, rational input and independence oracle. In the prize
bound the size parameter includes the ceiling of the reciprocal accuracy.
The face, prize, signed and marginal guarantees also hold on real inputs
with these same constants. -/
theorem algorithms (signing : Discrepancy.MatrixSigning) (ls : LightSpanner)
    (R : OptimizationRoutines) :
    Time.Poly R.proposalBudget ∧ Time.Poly R.faceBudget ∧ Time.Poly R.prizeBudget ∧
    ∃ (Cf : ℝ) (Λ s d : ℕ), 0 < Cf ∧ 1 ≤ Λ ∧ 0 < PrizeAlgorithm.constant Cf Λ ∧
      0 < combined Cf Λ ∧ R.Runs signing Cf Λ s d ∧ FaceTreeAt Cf ∧
      (∀ η : ℝ, 0 < η → η < 1 → PrizeAt η (PrizeAlgorithm.constant Cf Λ / η^20)) ∧
      ∀ {n m : ℕ}, 0 < n → ∀ (G : Graph n m) (x : EdgeVec m), x ∈ G.poly →
        CostRounding G (combined Cf Λ) x ∧ ExactMarginals G (combined Cf Λ) x ∧
          (RationalPoint x → RationalMarginals G (combined Cf Λ) x) := by
  obtain ⟨_,hB,hF,hP,Cf,Λ,s,d,hf,hΛ,hp,hc,ha⟩ :=
    bounded_algorithm signing.signing ls R.deletion R.cuts R.pricedLP R.ellipsoid R.basic
      R.poly (packingBudget_poly R.poly) (shared_rank R.prize R.calls R.poly)
  refine ⟨hB,hF,hP,Cf,Λ,s,d,hf,hΛ,hp,hc,?_,
    ha.real_results R.prize R.calls (R.helpers signing) hf⟩
  intro m
  obtain ⟨A,hq,hr,h⟩ := ha m (R.prize m) (R.calls m)
  exact ⟨A,hq,hr,fun G => h G (R.helpers signing)⟩

end ThinTrees
