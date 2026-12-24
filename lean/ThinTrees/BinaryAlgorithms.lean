module

public import ThinTrees.BinaryInput
public import ThinTrees.MatroidPartition
public import ThinTrees.NumericalFamily

@[expose] public section

/-! # Uniform oracle bounds in the total binary input length

Each bound refers to the same deterministic routines as its output
guarantee. The independence oracle in the prize theorem costs one unit
per query. For the other primitives these results use the call and
arithmetic charges of NumericalRun, including the solver ledger.
-/

noncomputable section
namespace ThinTrees
open Marginal CostLP FaceAlgorithm PrizeAlgorithm PrizeAlgorithm.SolverWork

variable {n m Λ a d e : ℕ} {Cf : ℝ} {G : Graph (n+1) m} {q j f : ℕ → ℕ}
  {o : Oracles m} {r : Rates} {A : Half m Λ} {F : FaceRoutine G Cf}
  {U : Procedures G Refined.width j} {W : ProposalCost G}
  {D : IntegerCut.Solver} {S : TableSolver f} {E : Ellipsoid} {basic : BasicLP}
  {V : Runtime o r}

/-- The exponent is common to the four procedures. The reciprocal
accuracy enters only the prize bound. -/
structure BinaryRun (A : Half m Λ) (F : FaceRoutine G Cf)
    (U : Procedures G Refined.width j) (W : ProposalCost G) (D : IntegerCut.Solver)
    (S : TableSolver f) (E : Ellipsoid) (basic : BasicLP) (V : Runtime o r)
    (q : ℕ → ℕ) (a d e : ℕ) : Prop where
  numerical : NumericalRun A F U W D S E basic V q a d e
  face : ∀ x (hx : real x ∈ G.poly),
    let T := (U.evaluate hx).1
    T ∈ G.faceBases (real x) ∧ G.Thin Cf (real x) T ∧
    Fintype.card (U.product x hx).InitialRecord ≤ 2*m*n ∧
    U.charged hx + U.extra W hx ≤ ((BinaryInput.base G x).length+2)^e
  prize : ∀ (η : ℚ), (0:ℝ) < η → (η:ℝ) < 1 →
    ∀ (x y p : QVector m) (hx : real x ∈ G.poly), (∀ i, 0 ≤ real y i) →
      (∀ i, real y i ≤ real x i) → (∀ i, 0 ≤ real p i) →
    ∀ B : Set (Label m), B.Nonempty → HasExchange B → real y ∈ independencePoly B →
    ∀ oracle, MoveSearch.Correct B oracle →
      let plan := A.solve F x y p η
      let I := plan.run oracle
      let b := inputSize (n+1) x y p η
      let w := walk G (F.run x)
      let path := A.logSearch G w p y η oracle 0 (Nat.clog 2 m + 1)
      let limit := ((BinaryInput.prize G x y p η).length + ⌈η⁻¹⌉₊ + 2)^e
      I ∈ independentSets B ∧
      (1-(η:ℝ))*cost (real p) (real y) ≤ cost (real p) (incidence I) ∧
      G.Thin (PrizeAlgorithm.constant Cf Λ/(η:ℝ)^20) (real x) I ∧
      plan.cost oracle ≤ limit ∧
      ∃ L, NumericalTrace A G w p η o oracle b path.2 L ∧
        expense A F U x y p η oracle hx + (L.flatMap (fun z => z.glsLog o oracle p η)).length +
          (L.flatMap (fun z => z.dkvLog o oracle p η)).length + U.extra W hx +
            V.amount b p η oracle L ≤ limit
  joint : ∀ x, real x ∈ G.poly →
    let round := controller A F D S.lp x
    let costs := (traced E x round (limit E x)).objectives
    Guarantee G (combined Cf Λ) x E basic round ∧
    ∃ u : QVector m → ℕ, (∀ c, V.SignedRecords A F D S x c (u c)) ∧
      (∀ c, signedWork A F U W D S q x c + u c ≤ ((BinaryInput.signed G x c).length+2)^e) ∧
      actualMasterWork A F U W D S E basic q x + (costs.map u).sum ≤
        ((BinaryInput.base G x).length+2)^e

theorem NumericalRun.binary (h : NumericalRun A F U W D S E basic V q a d e) :
    BinaryRun A F U W D S E basic V q a d e := by
  refine ⟨h,?_,?_,?_⟩
  · intro x hx T
    obtain ⟨he,hcopies,_⟩ := h.run.face x hx
    obtain ⟨ht,hs⟩ := F.spec x hx
    rw [he] at ht hs
    exact ⟨ht,hs,hcopies,(h.face x hx).trans (Nat.pow_le_pow_left
      (Nat.add_le_add_right (Nat.le_of_succ_le (BinaryInput.base_bound hx)) _) _)⟩
  · intro η hl hu x y p hx hy hyx hp B hb hex hi oracle ho plan I b w path limit
    obtain ⟨_,hm,hp',ht⟩ := h.run.prize η hl hu x y p hx hy hyx hp B hb hex hi oracle ho
    obtain ⟨L,hL,hc⟩ := h.prize η hl hu x y p hx hy hyx hp B hb hex hi oracle ho
    have hb' : (b+2)^e ≤ limit :=
      Nat.pow_le_pow_left (Nat.add_le_add_right (BinaryInput.prize_bound hx y p η) _) _
    refine ⟨hm,hp',ht,le_trans ?_ (hc.trans hb'),L,hL,hc.trans hb'⟩
    have hq : plan.cost oracle ≤ expense A F U x y p η oracle hx := by
      unfold expense PrizeAlgorithm.charges
      exact (Nat.le_add_right _ _).trans (Nat.le_add_left _ _)
    exact hq.trans (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  intro x hx round costs
  obtain ⟨u,hu,hc,hd⟩ := h.joint x hx
  exact ⟨(h.run.joint x hx).1,u,hu,fun c => (hc c).trans (Nat.pow_le_pow_left
      (Nat.add_le_add_right (BinaryInput.signed_bound hx c) _) _),
    hd.trans (Nat.pow_le_pow_left
      (Nat.add_le_add_right (Nat.le_of_succ_le (BinaryInput.base_bound hx)) _) _)⟩

def OptimizationRoutines.BinaryRuns (R : OptimizationRoutines)
    (signing : Discrepancy.MatrixSigning) (V : ∀ m, Runtime (R.prize m) r)
    (Cf : ℝ) (Λ a d e : ℕ) : Prop :=
  ∀ m, ∃ A : Half m Λ, A.queries = (R.prize m).queries ∧ A.run = (R.prize m).run ∧
    ∀ {n} (G : Graph (n+1) m), ∃ F : FaceRoutine G Cf,
      BinaryRun A F (R.procedures signing G) (R.proposalCost signing G)
        R.cuts R.pricedLP R.ellipsoid R.basic (V m) R.queries a d e

/-- Section 1 with the explicit-copy partition subroutine of Section 2.1.
The real conclusions use exactly the constants of these rational runs. -/
theorem algorithms_binary (signing : Discrepancy.MatrixSigning) (ls : LightSpanner)
    (R : OptimizationRoutines) (P : MatroidPartition) (V : ∀ m, Runtime (R.prize m) r) :
    ∃ (Cf : ℝ) (Λ a d e : ℕ), 0 < Cf ∧ 1 ≤ Λ ∧ 0 < PrizeAlgorithm.constant Cf Λ ∧
      0 < combined Cf Λ ∧ (P.routines R).BinaryRuns signing V Cf Λ a d e ∧ FaceTreeAt Cf ∧
      (∀ η : ℝ, 0 < η → η < 1 → PrizeAt η (PrizeAlgorithm.constant Cf Λ / η^20)) ∧
      ∀ {n m : ℕ}, 0 < n → ∀ (G : Graph n m) (x : EdgeVec m), x ∈ G.poly →
        CostRounding G (combined Cf Λ) x ∧ ExactMarginals G (combined Cf Λ) x ∧
          (RationalPoint x → RationalMarginals G (combined Cf Λ) x) := by
  obtain ⟨C,k,s,t,u,hC,hk,hp,hc,hr,hreal⟩ := algorithms_numerical signing ls (P.routines R) V
  refine ⟨C,k,s,t,u,hC,hk,hp,hc,?_,hreal⟩
  intro m
  obtain ⟨A,hq,ha,h⟩ := hr m
  refine ⟨A,hq,ha,?_⟩
  intro n G
  obtain ⟨F,hf⟩ := h G
  exact ⟨F,hf.binary⟩

end ThinTrees
