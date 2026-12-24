module

public import ThinTrees.Aggregate
public import ThinTrees.TreePacking
public import ThinTrees.EJInput
public import ThinTrees.Light

@[expose] public section

/-! # A common rational controller for the four statements in Section 1

All costs in this file are oracle costs. The two imported mathematical
results and the numerical solver interfaces are explicit. The bit bounds
in the constituent files cover the data at the calls. The execution of
each solver, including the proposal routine for Lemma 2.1, is separate.
-/

noncomputable section
namespace ThinTrees
open Marginal CostLP PrizeAlgorithm FaceAlgorithm

variable {n m Λ₀ : ℕ} {Cf : ℝ} {G : Graph (n+1) m} {q j f : ℕ → ℕ}

structure ReductionRun (A : Half m Λ₀) (F : FaceRoutine G Cf) (U : Procedures G Refined.width j)
    (D : IntegerCut.Solver) (S : TableSolver f) (E : Ellipsoid) (basic : BasicLP)
    (o : Oracles m) (q : ℕ → ℕ) (d : ℕ) : Prop where
  face : Measured U F
  prize : PrizeGuarantee G (PrizeAlgorithm.constant Cf Λ₀) o (A.solve F)
  numerical : ∀ (η : ℚ), (0:ℝ) < η → (η:ℝ) < 1 →
    ∀ (x y p : QVector m) (hx : real x ∈ G.poly), (∀ i, 0 ≤ real y i) →
      (∀ i, real y i ≤ real x i) → (∀ i, 0 ≤ real p i) →
    ∀ B : Set (Label m), B.Nonempty → HasExchange B → real y ∈ independencePoly B →
    ∀ oracle, MoveSearch.Correct B oracle → Priced A F U o q x y p η oracle hx
  joint : ∀ x, real x ∈ G.poly →
    let oracle := controller A F D S.lp x
    Guarantee G (combined Cf Λ₀) x E basic oracle ∧
    Verified A F D S.lp E basic x q f ∧
    (∀ c, Nested A F U D S o q x c) ∧
    masterWork A F D S E basic q j x ≤ (n+1+m+Marginal.bits x+2)^d

/-- A polynomial exponent fixed before the graph, the costs, or the
accuracy are supplied. The cut solver is used for membership, product
preparation and the two extended formulations on each signed query. -/
theorem reduction_run (D : IntegerCut.Solver) (S : TableSolver f) (E : Ellipsoid)
    (basic : BasicLP) (ls : LightSpanner) (hq : Time.Poly q) (hj : Time.Poly j)
    (hf : 0 < Cf) :
    ∃ Λ₀ d : ℕ, 1 ≤ Λ₀ ∧ 0 < combined Cf Λ₀ ∧
    ∀ m (o : Oracles m), RankQueries o q →
    ∃ A : Half m Λ₀, A.queries = o.queries ∧ A.run = o.run ∧
    ∀ {n} {G : Graph (n+1) m} (F : FaceRoutine G Cf)
      (U : Procedures G Refined.width j), Measured U F →
      ReductionRun A F U D S E basic o q d := by
  obtain ⟨Λ,hΛ,hs⟩ := half_exact ls.input
  obtain ⟨d,hd⟩ := uniform_work D S E basic Cf hq hj
  refine ⟨Λ,d,hΛ,combined_pos hf _,?_⟩
  intro m o ho
  obtain ⟨A,ha,hr⟩ := hs m o
  refine ⟨A,ha,hr,?_⟩
  intro n G F U hm
  refine ⟨hm,A.prize_guarantee F (by omega) hf hΛ o ha,?_,?_⟩
  · intro η he hu x y p hx hy hyx hp B hb hex hi oracle ht
    exact priced A F U hf hΛ hm ha hr hq hj ho hx ht hb hex hy hyx hi hp he hu
  · intro x hx
    have h := verified A F D S.lp E basic (q := q) (by omega) hf hΛ hx
      (by rw [ha]; exact rank_cap hq ho) S.bounded
    exact ⟨h.result.correct,h,fun c =>
      nested A F U D S hf hΛ hm ha hr hq hj ho (h.signed c).signed,hd A F x hx h⟩

/-- All oracle calls are run with the same signing, rank, and LP
implementations throughout a graph instance. -/
def ProgramFamily (D : IntegerCut.Solver) (S : TableSolver f) (E : Ellipsoid)
    (basic : BasicLP) (q j : ℕ → ℕ) (Cf : ℝ) (Λ₀ d : ℕ) :=
  ∀ m (o : Oracles m), RankQueries o q →
    ∃ A : Half m Λ₀, A.queries = o.queries ∧ A.run = o.run ∧
      ∀ {n} (G : Graph (n+1) m), ∃ P : Proposals G Refined.width,
      ∀ V : Solvers j, ∃ F : FaceRoutine G Cf,
        ReductionRun A F (Procedures.from_prep V (IntegerCut.routine D m) (prepare D G) P)
          D S E basic o q d

theorem algorithmic_reduction (signing : Discrepancy.RankOneSigning) (ls : LightSpanner)
    (lp : Site.Demand.Table.Solver) (D : IntegerCut.Solver) (S : TableSolver f)
    (E : Ellipsoid) (basic : BasicLP) (hq : Time.Poly q) (hj : Time.Poly j)
    (rank : RankInput j) :
    Nonempty (Solvers j) ∧ Time.Poly (ingredientBound q j) ∧ Time.Poly Refined.matrixBudget ∧
    ∃ (Cf : ℝ) (Λ₀ d : ℕ), 0 < Cf ∧ 1 ≤ Λ₀ ∧ 0 < combined Cf Λ₀ ∧
      ProgramFamily D S E basic q j Cf Λ₀ d := by
  obtain ⟨_,Cf,hf,hface⟩ := face_controller Refined.width_poly hj (Refined.sized treePacking lp)
  obtain ⟨Λ,d,hΛ,hc,run⟩ := reduction_run D S E basic ls hq hj hf
  refine ⟨solvers_exist signing.ej rank,ingredient_poly hq hj,Refined.matrix_poly,Cf,Λ,d,hf,hΛ,hc,?_⟩
  intro m o ho
  obtain ⟨A,ha,hr,hs⟩ := run m o ho
  refine ⟨A,ha,hr,?_⟩
  intro n G
  obtain ⟨P,hP⟩ := hface G
  refine ⟨P,fun V => ?_⟩
  obtain ⟨F,hm⟩ := hP V (IntegerCut.routine D m) (prepare D G) (membership D G (by omega))
  exact ⟨F,hs F _ hm⟩

end ThinTrees
