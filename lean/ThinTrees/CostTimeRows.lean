module

public import ThinTrees.CostTimeSolver

@[expose] public section

/-! # Dense row visits while constructing the signed LP

Charge one dense scan of the output table of every subproblem. In
particular this includes the masks and embeddings of both children of
each inner node, with all zero entries padded out. The basic operation
counted here is a cell visit.
-/

namespace ThinTrees.CostLP
open Marginal PrizeAlgorithm MoveSearch Finset

variable {n m Λ₀ : ℕ} {f q : ℕ → ℕ} {Cf : ℝ} {G : Graph n m}

namespace Formulation

def cells (P : Formulation m) := (P.rows+m+2)*(m+P.auxCount+2)

def visits : Formulation m → ℕ
  | P@(.leaf _ _ _) => P.cells
  | P@(.split _ L R) => L.visits + R.visits + P.cells

theorem cells_eq (P : Formulation m) :
    P.cells = (Fintype.card P.table.RowId+m+2)*(m+Fintype.card P.table.Aux+2) := by
  rw [P.table_dimensions.1,P.table_dimensions.2,cells]

theorem visits_le (P : Formulation m) : P.visits ≤ P.nodes * P.cells := by
  induction P with
  | leaf => simp [visits,nodes]
  | split D L R hl hr =>
    have left : L.cells ≤ (split D L R).cells := by
      simp only [cells,rows,auxCount]
      gcongr <;> omega
    have right : R.cells ≤ (split D L R).cells := by
      simp only [cells,rows,auxCount]
      gcongr <;> omega
    rw [visits,nodes,Nat.succ_mul,add_mul]
    exact Nat.add_le_add (Nat.add_le_add (hl.trans (Nat.mul_le_mul_left _ left))
      (hr.trans (Nat.mul_le_mul_left _ right))) le_rfl

end Formulation

def cellBound (n m : ℕ) :=
  2*(n+1) * (((n+1)*Formulation.rowBound n m+m+2) * (m+(n+1)*(n*n*m)+2))

theorem Built.visits {L : CutRoutine m} {x : QVector m} {b : ℕ}
    (h : Built L G x b) : (L.build n G x).1.visits ≤ cellBound n m := by
  have hs : max 1 (n-1) ≤ n+1 := by omega
  have hr := h.formulation.size.trans (Nat.mul_le_mul_right _ hs)
  have hv := h.formulation.vars.trans (Nat.mul_le_mul_right _ hs)
  refine (Formulation.visits_le _).trans (Nat.mul_le_mul h.nodes ?_)
  unfold Formulation.cells
  gcongr

variable (A : Half m Λ₀) (F : FaceRoutine G Cf) (D : IntegerCut.Solver) (S : TableSolver f)

theorem TableSolver.on_execution {x : QVector m} (hn : 0 < n)
    (hx : real x ∈ G.poly) (c : QVector m) :
    let R := execute A F D S.lp x c
    S.solve R.first.table (cap x) c = (R.z,R.price) ∧
    (∀ y, R.first.table.projects y ↔ y ∈ G.face (real x)) ∧
    R.first.table.length (cap x) c ≤ tableBound n m (Marginal.bits x) (Marginal.bits c) ∧
    TableSolution R.first.table (cap x) c R.z R.price ∧
    R.first.visits ≤ cellBound n m := by
  have hb := built (IntegerCut.routine D m) hn hx le_rfl
  have ht := (IntegerCut.routine D m).traced hb
  obtain ⟨hp,hs,hz⟩ := S.input D hn hx c
  simp only [execute,ht.product]
  exact ⟨rfl,hp,hs,hz,hb.visits⟩

def visitCount (E : Ellipsoid) (x : QVector m) :=
  let log := traced E x (controller A F D S.lp x) (limit E x)
  (log.objectives.map fun c => (execute A F D S.lp x c).first.visits).sum

theorem visit_bound (E : Ellipsoid) {x : QVector m} (hn : 0 < n)
    (hx : real x ∈ G.poly) {basic : BasicLP} (h : Verified A F D S.lp E basic x q f) :
    visitCount A F D S E x ≤ limit E x * cellBound n m := by
  unfold visitCount
  refine le_trans (List.sum_le_length_nsmul _ (cellBound n m) ?_) ?_
  · intro j hj
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hj
    exact (TableSolver.on_execution A F D S hn hx c).2.2.2.2
  rw [List.length_map,smul_eq_mul]
  exact Nat.mul_le_mul_right _ h.result.master.records.2.2.1

theorem visit_poly (k : ℕ) : Time.Poly (fun a => masterLimit k a * cellBound a a) := by
  refine (((Time.Poly.id.add Time.Poly.id).add (.const 3)).pow k).mul ?_
  unfold cellBound Formulation.rowBound
  repeat' first | exact Time.Poly.id | exact Time.Poly.const _ |
    apply Time.Poly.add | apply Time.Poly.mul

theorem TableSolver.total (E : Ellipsoid) (basic : BasicLP) (hq : Time.Poly q) :
    ∃ d : ℕ, ∀ {n m Λ₀ : ℕ} {G : Graph n m} (A : Half m Λ₀) (F : FaceRoutine G Cf)
      (x : QVector m), 0 < n → real x ∈ G.poly → Verified A F D S.lp E basic x q f →
      totalWork A F D S.lp E basic x + visitCount A F D S E x ≤ (n+m+Marginal.bits x+2)^d := by
  obtain ⟨d,hd⟩ := ((full_poly S.poly hq E.exponent).add (visit_poly E.exponent)).power_bound
  refine ⟨d,?_⟩
  intro n m Λ₀ G A F x hn hx h
  refine le_trans (Nat.add_le_add (full_le A F D S.lp E basic S.poly hq h)
    ((visit_bound A F D S E hn hx h).trans ?_)) (hd (n+m+Marginal.bits x))
  have hn' : n ≤ n+m+Marginal.bits x := by omega
  have hm' : m ≤ n+m+Marginal.bits x := by omega
  apply Nat.mul_le_mul
  · unfold limit budget masterLimit
    exact Nat.pow_le_pow_left (by omega) _
  unfold cellBound Formulation.rowBound
  gcongr

end ThinTrees.CostLP
