module

public import ThinTrees.CostTimeCut
public import ThinTrees.MarginalTimePoly

@[expose] public section

/-! # Executing the signed oracle with two recorded product searches

Both searches call the same integer-capacity minimum-cut solver. The
following simulation identifies the exact LP, the second search input,
all masks and minimizers and the subsequent adaptive independence plan.
-/

namespace ThinTrees.CostLP
open Marginal MoveSearch PrizeAlgorithm Finset

variable {n m b N Λ₀ Q : ℕ} {G : Graph n m} {x c : QVector m} {Cf : ℝ}
  (A : Half m Λ₀) (F : FaceRoutine G Cf) (D : IntegerCut.Solver) (lp : PrimalDual)

namespace IntegerCut
/-- In every actual page the solver receives integers satisfying the
encoding bound, and every answer minimizes the encoded objective. -/
theorem page_inputs {P : Page m} (h : P.Good (routine D m) N b) :
    ∀ t C, (t,C) ∈ P.answers →
      let H := data P.G P.x t
      (∀ a, (H a).2.2 ≤ 2^capacityBits N m b) ∧ C = D.solve H ∧
      ∀ U, value H C ≤ value H U := by
  intro t C hc
  rw [h.2.1] at hc
  obtain ⟨u,_,he⟩ := List.mem_map.mp hc
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  exact ⟨capacity_bound h.1.2.1 h.1.1 _,rfl,D.minimum _⟩
end IntegerCut

structure Execution (m : ℕ) where
  first : Formulation m
  pages : List (Page m)
  z : QVector m
  price : QVector m
  second : Formulation m
  next : List (Page m)
  steps : IndependencePlan m (Label m)

def execute (x c : QVector m) : Execution m :=
  let L := IntegerCut.routine D m
  let first := L.trace n G x
  let zp := lp.solve first.1 (cap x) c
  let second := L.trace n G zp.1
  ⟨first.1,first.2,zp.1,zp.2,second.1,second.2,plan A F zp.1 zp.2⟩

namespace Execution
variable (R : Execution m)

def answer := R.steps.run (R.second.test univ)
def calls := R.steps.cost (R.second.test univ)
def cuts := ((R.pages ++ R.next).map fun P => P.answers.length).sum
def scans := ((R.pages ++ R.next).map Page.work).sum
def work := 3 + R.cuts + R.calls + inspect R.second R.steps + R.scans

end Execution

def quota (n m Q : ℕ) := queryUnits n m Q + 2 * CutRoutine.workBound n m

/-- The two page sets cover x and the new primal solution z. A page
contains one answer for each ordered triple with no duplicates removed. -/
structure Evaluated (x c : QVector m) (N Q b : ℕ) (T : Label m) : Prop where
  signed : Signed A F (IntegerCut.routine D m) lp x c N Q b T
  trace : let R := execute A F D lp x c
    R.answer = T ∧ R.calls ≤ queryCount m Q ∧ R.cuts ≤ 2*cutCount n ∧
    R.work ≤ quota n m Q ∧
    (∀ P ∈ R.pages, P.Good (IntegerCut.routine D m) n (Marginal.bits x)) ∧
    (∀ P ∈ R.next, P.Good (IntegerCut.routine D m) n b) ∧
    Certificate R.first (cap x) c R.z R.price ∧
    Marginal.bits R.z ≤ b ∧ Marginal.bits R.price ≤ b

theorem evaluated {T : Label m} (h : Signed A F (IntegerCut.routine D m) lp x c N Q b T) :
    Evaluated A F D lp x c N Q b T := by
  let L := IntegerCut.routine D m
  change Signed A F L lp x c N Q b T at h
  have hx := L.traced h.first
  obtain ⟨hsol,hz,hp,hb,ha,hq,hi⟩ := h.solution
  have hs := L.traced hb
  refine ⟨h,?_⟩
  simp only [execute,Execution.answer,Execution.calls,Execution.work,Execution.cuts,Execution.scans,
    List.map_append,List.sum_append,show IntegerCut.routine D m = L from rfl,
    hx.product,hs.product,hx.solves,hs.solves]
  refine ⟨ha,hq,?_,?_,hx.good,hs.good,hsol,hz,hp⟩
  · rw [two_mul]
    exact Nat.add_le_add h.first.calls hb.calls
  · have hh := charged A F L lp h
    unfold charges at hh
    rw [quota,two_mul]
    rw [← Nat.add_assoc 3]
    exact Nat.add_le_add hh (Nat.add_le_add hx.work hs.work)

/-- The traced implementation computes the already verified signed oracle.
Its work and bit bounds hold for every objective, including objectives
which are never seen by the ellipsoid algorithm. -/
theorem execution (hn : 0 < n) (hf : 0 < Cf) (hΛ : 1 ≤ Λ₀) (hx : real x ∈ G.poly)
    (hQ : ∀ k < 8*m, A.queries k ≤ Q) {f : ℕ → ℕ} (hlp : OutputBound lp f) (c : QVector m) :
    Evaluated A F D lp x c (Marginal.bits c) Q
      (f (tableBound n m (Marginal.bits x) (Marginal.bits c)))
      ((A.components F hn hf hΛ).oracle (IntegerCut.routine D m) lp x c) :=
  evaluated A F D lp (signed A F _ lp hn hf hΛ hx hQ hlp le_rfl)

end ThinTrees.CostLP
