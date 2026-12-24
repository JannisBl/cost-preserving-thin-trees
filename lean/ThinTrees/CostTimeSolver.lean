module

public import ThinTrees.CostTimeTable
public import ThinTrees.MarginalTimeAlgorithm

@[expose] public section

/-! # The actual signed-cost LP call

The numerical routine receives row supports, senses, integer right hand
sides, coordinate bounds and an objective. Its contract is uniform in the
table. In particular neither the graph nor a membership oracle for the
face is supplied to the solver.
-/

namespace ThinTrees.CostLP
open Marginal PrizeAlgorithm MoveSearch Finset

variable {n m : ℕ} {f q : ℕ → ℕ} {Cf : ℝ}

def Table.rhsBits (T : Table m) := univ.sup fun i => (T.row i).rhs.natAbs.size

/-- Dense table, including coordinate caps, objective, dimensions, row
senses and signed rational entries. -/
def Table.length (T : Table m) (b c : QVector m) :=
  (Fintype.card T.RowId+m+2) * (m+Fintype.card T.Aux+2) *
    (2*(T.rhsBits+Marginal.bits b+Marginal.bits c+1)+2)

theorem Formulation.length_le (P : Formulation m) (b c : QVector m) :
    P.table.length b c ≤ tableSize P b c := by
  have hr : P.table.rhsBits ≤ P.maxOrder+1 := by
    refine Finset.sup_le fun i _ => ?_
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (P.rhs_bound i)
  rw [Table.length,tableSize,P.table_dimensions.1,P.table_dimensions.2]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _)

structure TableSolution (T : Table m) (b c z p : QVector m) : Prop where
  primal : T.projects (real z)
  cap : ∀ i, z i ≤ b i
  sign : ∀ i, 0 ≤ p i
  dual : ∀ y, T.projects y →
    cost (real c) (real z) ≤ cost (real c) y + cost (real p) y - cost (real p) (real b)

theorem table_solution (P : Formulation m) (b c z p : QVector m) :
    TableSolution P.table b c z p ↔ Certificate P b c z p :=
  ⟨fun h => ⟨(P.table_exact _).mp h.primal,h.cap,h.sign,
    fun y hy => h.dual y ((P.table_exact y).mpr hy)⟩,
   fun h => ⟨(P.table_exact _).mpr h.primal,h.cap,h.sign,
    fun y hy => h.dual y ((P.table_exact y).mp hy)⟩⟩

/-- Generic exact LP interface with polynomial width for primal points
and prices of the coordinate bounds. -/
structure TableSolver (f : ℕ → ℕ) where
  poly : Time.Poly f
  solve {m : ℕ} (T : Table m) (b c : QVector m) : QVector m × QVector m
  correct {m : ℕ} (T : Table m) (b c : QVector m) :
    IsCompact {y | T.projects y} →
    (∃ y, T.projects y ∧ ∀ i, y i ≤ real b i) →
    TableSolution T b c (solve T b c).1 (solve T b c).2
  width {m : ℕ} (T : Table m) (b c : QVector m) :
    let zp := solve T b c
    TableSolution T b c zp.1 zp.2 →
      Marginal.bits zp.1 ≤ f (T.length b c) ∧ Marginal.bits zp.2 ≤ f (T.length b c)

def TableSolver.lp (S : TableSolver f) : PrimalDual where
  solve P b c := S.solve P.table b c
  correct P b c hc he := by
    apply (table_solution P b c _ _).mp
    apply S.correct
    · simp only [P.table_exact]; exact hc
    · simp only [P.table_exact]; exact he

theorem TableSolver.bounded (S : TableSolver f) : OutputBound S.lp f := by
  refine ⟨S.poly,?_⟩
  intro m P b c zp h
  obtain ⟨hz,hp⟩ := S.width P.table b c ((table_solution P b c _ _).mpr h)
  have hh := S.poly.mono (P.length_le b c)
  exact ⟨hz.trans hh,hp.trans hh⟩

theorem TableSolver.input (S : TableSolver f) (D : IntegerCut.Solver) {G : Graph n m}
    {x : QVector m} (hn : 0 < n) (hx : real x ∈ G.poly) (c : QVector m) :
    let P := ((IntegerCut.routine D m).build n G x).1
    let zp := S.solve P.table (cap x) c
    (∀ y, P.table.projects y ↔ y ∈ G.face (real x)) ∧
    P.table.length (cap x) c ≤ tableBound n m (Marginal.bits x) (Marginal.bits c) ∧
    TableSolution P.table (cap x) c zp.1 zp.2 := by
  intro P zp
  have hm := (built (IntegerCut.routine D m) hn hx le_rfl).formulation
  exact ⟨fun y => (P.table_exact y).trans (hm.exact y),
    (P.length_le _ _).trans (table_bound _ hn hx le_rfl),
    (table_solution _ _ _ _ _).mpr (certificate S.lp hm hx c)⟩

/-- Run the cost and marginal algorithms with the explicit LP table. -/
theorem TableSolver.algorithm (S : TableSolver f) (D : IntegerCut.Solver)
    (E : Ellipsoid) (basic : BasicLP) (hls : SpannerInput) (hf : 0 < Cf) (hq : Time.Poly q) :
    ∃ d Λ₀ : ℕ, 1 ≤ Λ₀ ∧ ∀ m (o : Oracles m), RankQueries o q →
      ∃ A : Half m Λ₀, A.queries = o.queries ∧ A.run = o.run ∧
      ∀ {n : ℕ} (G : Graph n m), 0 < n → ∀ (F : FaceRoutine G Cf)
        (x : QVector m), real x ∈ G.poly →
        Verified A F D S.lp E basic x q f ∧
        totalWork A F D S.lp E basic x ≤ (n+m+Marginal.bits x+2)^d :=
  ThinTrees.CostLP.algorithm D S.lp E basic hls hf hq S.bounded

end ThinTrees.CostLP
