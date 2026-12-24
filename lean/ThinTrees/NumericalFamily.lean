module

public import ThinTrees.NumericalWork

@[expose] public section

/-! # Uniform numerical accounting for the rational algorithms

Fix the minimization plan and the charges of the numerical routines
before choosing a graph. The global assumption is the local contract on
each valid numerical transcript. The prize and signed procedures supply
their own transcripts. In the marginal case we charge every occurrence
of an objective in the master log, even when an objective repeats.
-/

noncomputable section
namespace ThinTrees.PrizeAlgorithm.SolverWork
open Marginal CostLP FaceAlgorithm

variable {n m Λ a d : ℕ} {Cf : ℝ} {G : Graph (n+1) m} {q j f : ℕ → ℕ}
  {o : Oracles m} {r : Rates} {A : Half m Λ} {F : FaceRoutine G Cf}
  {U : Procedures G Refined.width j} {W : ProposalCost G}
  {D : IntegerCut.Solver} {S : TableSolver f} {E : Ellipsoid} {basic : BasicLP}
  {x y p c : QVector m} {η : ℚ} {oracle : Label m → Bool}

/-- A single implementation for a fixed ground set. Only the hypotheses
on individual central-cut and terminal calls are supplied by the solver. -/
structure Runtime (o : Oracles m) (r : Rates) where
  minimizer : Minimization o r
  ledger : Ledger m
  contract : ∀ {n Λ} {A : Half m Λ} {G : Graph n m} {w p η oracle b calls L},
    NumericalTrace A G w p η o oracle b calls L →
      Contract minimizer ledger b p η oracle L

namespace Runtime

variable (V : Runtime o r)

def amount (b : ℕ) (p : QVector m) (η : ℚ) (oracle : Label m → Bool)
    (L : List (Numerical m)) :=
  aggregate L (fun e => e.glsLog o oracle p η) (V.ledger.charge r b) +
    aggregate L (fun e => e.dkvLog o oracle p η) V.ledger.terminal

def Records (A : Half m Λ) (F : FaceRoutine G Cf) (x y p : QVector m) (η : ℚ)
    (oracle : Label m → Bool) (u : ℕ) :=
  let b := inputSize (n+1) x y p η
  let w := walk G (F.run x)
  let path := A.logSearch G w p y η oracle 0 (Nat.clog 2 m + 1)
  ∃ L, NumericalTrace A G w p η o oracle b path.2 L ∧ u = V.amount b p η oracle L

def SignedRecords (A : Half m Λ) (F : FaceRoutine G Cf) (D : IntegerCut.Solver)
    (S : TableSolver f) (x c : QVector m) (u : ℕ) :=
  let L := IntegerCut.routine D m
  let zp := S.lp.solve (L.build (n+1) G x).1 (cap x) c
  let test := (L.build (n+1) G zp.1).1.test Finset.univ
  V.Records A F zp.1 zp.1 zp.2 (1/2) test u

theorem receipt {u : ℕ} (h : V.Records A F x y p η oracle u) :
    bill A F o r x y p η oracle u := by
  obtain ⟨L,hL,hu⟩ := h
  exact ⟨L,hL,V.minimizer,V.ledger,V.contract hL,hu⟩

theorem signed_receipt {u : ℕ} (h : V.SignedRecords A F D S x c u) :
    signedBill A F D S o r x c u := by
  unfold SignedRecords at h
  exact V.receipt h

theorem signed_exists (h : Nested A F U D S o q x c) :
    ∃ u, V.SignedRecords A F D S x c u := by
  obtain ⟨_,⟨_,L,hL,_⟩,_⟩ := h
  exact ⟨_,L,hL,rfl⟩

/-- The same expansion L supplies both the number of external calls and
their charges. The face routine's internal proposal work is included. -/
theorem prize_work {hx : real x ∈ G.poly} {k : ℕ → ℕ}
    (h : ExpandedPriced A F U W o q k x y p η oracle hx) :
    let b := inputSize (n+1) x y p η
    let w := walk G (F.run x)
    let path := A.logSearch G w p y η oracle 0 (Nat.clog 2 m + 1)
    ∃ L, NumericalTrace A G w p η o oracle b path.2 L ∧
      expense A F U x y p η oracle hx + (L.flatMap (fun e => e.glsLog o oracle p η)).length +
        (L.flatMap (fun e => e.dkvLog o oracle p η)).length + U.extra W hx +
          V.amount b p η oracle L ≤ expandedIngredientBound q j k b + r.budget b := by
  obtain ⟨_,L,hL,hc⟩ := h
  exact ⟨L,hL,Nat.add_le_add hc (((V.contract hL).total hL).2.2.1)⟩

/-- Use a single charge for each objective, both in a standalone query
and in every occurrence on the master path. -/
theorem joint_work (h : BoundedRun A F U W D S E basic o q a d) (hx : real x ∈ G.poly) :
    let costs := (traced E x (controller A F D S.lp x) (limit E x)).objectives
    ∃ u : QVector m → ℕ, (∀ c, V.SignedRecords A F D S x c (u c)) ∧
      (∀ c, signedWork A F U W D S q x c + u c ≤
        single f r a (n+1+m+Marginal.bits x+Marginal.bits c)) ∧
      actualMasterWork A F U W D S E basic q x + (costs.map u).sum ≤
        master f r E.exponent d (n+1+m+Marginal.bits x) := by
  obtain ⟨_,_,hs,_⟩ := h.joint x hx
  choose u hu using fun c => V.signed_exists (hs c).1
  have hb c := V.signed_receipt (hu c)
  exact ⟨u,hu,fun c => single_work h hx (hb c),master_work h hx r u (fun c _ => hb c)⟩

end Runtime
end ThinTrees.PrizeAlgorithm.SolverWork

namespace ThinTrees
open Marginal CostLP FaceAlgorithm PrizeAlgorithm PrizeAlgorithm.SolverWork

variable {n m Λ a d e : ℕ} {Cf : ℝ} {G : Graph (n+1) m} {q j f : ℕ → ℕ}
  {o : Oracles m} {r : Rates} {A : Half m Λ} {F : FaceRoutine G Cf}
  {U : Procedures G Refined.width j} {W : ProposalCost G}
  {D : IntegerCut.Solver} {S : TableSolver f} {E : Ellipsoid} {basic : BasicLP}

/-- One exponent for all four work estimates, fixed before choosing the
graph, matroid, objective, or requested accuracy. The underlying run
retains the output guarantees and the original oracle counts. -/
structure NumericalRun (A : Half m Λ) (F : FaceRoutine G Cf)
    (U : Procedures G Refined.width j) (W : ProposalCost G) (D : IntegerCut.Solver)
    (S : TableSolver f) (E : Ellipsoid) (basic : BasicLP) (V : Runtime o r)
    (q : ℕ → ℕ) (a d e : ℕ) : Prop where
  run : BoundedRun A F U W D S E basic o q a d
  face : ∀ z (hz : real z ∈ G.poly),
    U.charged hz + U.extra W hz ≤ (n+1+m+Marginal.bits z+2)^e
  prize : ∀ (η : ℚ), (0:ℝ) < η → (η:ℝ) < 1 →
    ∀ (x y p : QVector m) (hx : real x ∈ G.poly), (∀ i, 0 ≤ real y i) →
      (∀ i, real y i ≤ real x i) → (∀ i, 0 ≤ real p i) →
    ∀ B : Set (Label m), B.Nonempty → HasExchange B → real y ∈ independencePoly B →
    ∀ oracle, MoveSearch.Correct B oracle →
      let b := inputSize (n+1) x y p η
      let w := walk G (F.run x)
      let path := A.logSearch G w p y η oracle 0 (Nat.clog 2 m + 1)
      ∃ L, NumericalTrace A G w p η o oracle b path.2 L ∧
        expense A F U x y p η oracle hx + (L.flatMap (fun z => z.glsLog o oracle p η)).length +
          (L.flatMap (fun z => z.dkvLog o oracle p η)).length + U.extra W hx +
            V.amount b p η oracle L ≤ (b+2)^e
  joint : ∀ x, real x ∈ G.poly →
    let costs := (traced E x (controller A F D S.lp x) (limit E x)).objectives
    ∃ u : QVector m → ℕ, (∀ c, V.SignedRecords A F D S x c (u c)) ∧
      (∀ c, signedWork A F U W D S q x c + u c ≤
        (n+1+m+Marginal.bits x+Marginal.bits c+2)^e) ∧
      actualMasterWork A F U W D S E basic q x + (costs.map u).sum ≤
        (n+1+m+Marginal.bits x+2)^e

namespace OptimizationRoutines

variable {R : OptimizationRoutines} {signing : Discrepancy.MatrixSigning}

/-- The minimization plans, charges and rate polynomials are common to
all instances of each size. -/
def NumericalRuns (R : OptimizationRoutines) (signing : Discrepancy.MatrixSigning)
    (V : ∀ m, Runtime (R.prize m) r) (Cf : ℝ) (Λ a d e : ℕ) : Prop :=
  ∀ m, ∃ A : Half m Λ, A.queries = (R.prize m).queries ∧ A.run = (R.prize m).run ∧
    ∀ {n} (G : Graph (n+1) m), ∃ F : FaceRoutine G Cf,
      NumericalRun A F (R.procedures signing G) (R.proposalCost signing G)
        R.cuts R.pricedLP R.ellipsoid R.basic (V m) R.queries a d e

theorem Runs.numerical (h : R.Runs signing Cf Λ a d)
    (V : ∀ m, Runtime (R.prize m) r) :
    ∃ e, R.NumericalRuns signing V Cf Λ a d e := by
  have hj := packingBudget_poly R.poly
  have hp := Refined.Proposal.poly hj
  have hf : Time.Poly R.faceBudget := expandedFace_poly hj hp
  have hi : Time.Poly R.prizeBudget := expandedIngredient_poly R.poly hj hp
  have hs := single_poly R.pricedLP.poly r a
  have hm := master_poly R.pricedLP.poly r R.ellipsoid.exponent d
  obtain ⟨e,he⟩ := ((hf.add (hi.add r.budget_poly)).add (hs.add hm)).power_bound
  have h₁ (b) : R.faceBudget b ≤ (b+2)^e :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (he b))
  have h₂ (b) : R.prizeBudget b + r.budget b ≤ (b+2)^e :=
    (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans (he b))
  have h₃ (b) : single R.lpWidth r a b ≤ (b+2)^e :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_left _ _).trans (he b))
  have h₄ (b) : master R.lpWidth r R.ellipsoid.exponent d b ≤ (b+2)^e :=
    (Nat.le_add_left _ _).trans ((Nat.le_add_left _ _).trans (he b))
  refine ⟨e,fun m => ?_⟩
  obtain ⟨A,hq,hr,hA⟩ := h m
  refine ⟨A,hq,hr,?_⟩
  intro n G
  obtain ⟨F,run⟩ := hA G
  refine ⟨F,run,fun z hz => (run.face_work z hz).trans (h₁ _),?_,?_⟩
  · intro η hη hu x y p hx hy hyx hv B hb hex hI oracle ht
    obtain ⟨L,hL,hc⟩ := (V m).prize_work
      (run.prize_work η hη hu x y p hx hy hyx hv B hb hex hI oracle ht)
    exact ⟨L,hL,hc.trans (h₂ _)⟩
  intro x hx
  obtain ⟨u,hu,hc,hm'⟩ := (V m).joint_work run hx
  exact ⟨u,hu,fun c => (hc c).trans (h₃ _),hm'.trans (h₄ _)⟩

end OptimizationRoutines

/-- The algorithms theorem with the numerical work included under the
individual solver contracts. No per-instance bound is a hypothesis. -/
theorem algorithms_numerical (signing : Discrepancy.MatrixSigning) (ls : LightSpanner)
    (R : OptimizationRoutines) (V : ∀ m, Runtime (R.prize m) r) :
    ∃ (Cf : ℝ) (Λ a d e : ℕ), 0 < Cf ∧ 1 ≤ Λ ∧ 0 < PrizeAlgorithm.constant Cf Λ ∧
      0 < combined Cf Λ ∧ R.NumericalRuns signing V Cf Λ a d e ∧ FaceTreeAt Cf ∧
      (∀ η : ℝ, 0 < η → η < 1 → PrizeAt η (PrizeAlgorithm.constant Cf Λ / η^20)) ∧
      ∀ {n m : ℕ}, 0 < n → ∀ (G : Graph n m) (x : EdgeVec m), x ∈ G.poly →
        CostRounding G (combined Cf Λ) x ∧ ExactMarginals G (combined Cf Λ) x ∧
          (RationalPoint x → RationalMarginals G (combined Cf Λ) x) := by
  obtain ⟨_,_,_,C,k,s,t,hC,hk,hp,hc,h,real⟩ := algorithms signing ls R
  obtain ⟨u,hu⟩ := h.numerical V
  exact ⟨C,k,s,t,u,hC,hk,hp,hc,hu,real⟩

end ThinTrees
