module

public import ThinTrees.CostTimeExecution

@[expose] public section

/-! # Cost and marginal procedures with deterministic search traces

The master receives only the answers of the signed-cost algorithm. The
polynomial count charges every use of the mask, cut and graph scans
of both product searches, even if repeated inputs are not cached.
The numerical solvers and the two ingredient algorithms are separate
from this count.
-/

namespace ThinTrees.CostLP
open Marginal MoveSearch PrizeAlgorithm

variable {n m Λ₀ : ℕ} {G : Graph n m} {x : QVector m} {Cf : ℝ}
  (A : Half m Λ₀) (F : FaceRoutine G Cf) (D : IntegerCut.Solver) (lp : PrimalDual)
  (E : Ellipsoid) (basic : BasicLP) {f q : ℕ → ℕ}

def controller (x c : QVector m) := (execute A F D lp x c).answer

def totalWork (x : QVector m) :=
  let oracle := controller A F D lp x
  let log := traced E x oracle (limit E x)
  (log.objectives.map fun c => (execute A F D lp x c).work).sum +
    log.coordinates + basicTable m (Marginal.bits x) (columns x log.trees).card +
    resultSize (compute E basic x oracle)

structure Verified (x : QVector m) (q f : ℕ → ℕ) : Prop where
  result : Batch A F (IntegerCut.routine D m) lp E basic x (q (rankInput m)) f
    (controller A F D lp x)
  signed : ∀ c, Evaluated A F D lp x c (Marginal.bits c) (q (rankInput m))
    (f (tableBound n m (Marginal.bits x) (Marginal.bits c))) (controller A F D lp x c)

theorem verified (hn : 0 < n) (hf : 0 < Cf) (hΛ : 1 ≤ Λ₀) (hx : real x ∈ G.poly)
    (hQ : ∀ k < 8*m, A.queries k ≤ q (rankInput m)) (hlp : OutputBound lp f) :
    Verified A F D lp E basic x q f := by
  have ht := execution A F D lp hn hf hΛ hx hQ hlp
  have he : controller A F D lp x =
      (A.components F hn hf hΛ).oracle (IntegerCut.routine D m) lp x :=
    funext fun c => (ht c).trace.1
  constructor
  · rw [he]
    exact batch A F _ lp hn hf hΛ hx hQ hlp E basic
  intro c
  rw [he]
  exact ht c

theorem work_le (h : Verified A F D lp E basic x q f) :
    totalWork A F D lp E basic x ≤
      resources n m (Marginal.bits x) (limit E x) (q (rankInput m)) f +
        limit E x * (2*CutRoutine.workBound n m) := by
  let oracle := controller A F D lp x
  let log := traced E x oracle (limit E x)
  let w := fun c => (execute A F D lp x c).work
  have hl : log.objectives.length ≤ limit E x := h.result.master.records.2.2.1
  have hw : (log.objectives.map w).sum ≤ limit E x * quota n m (q (rankInput m)) := by
    refine le_trans (List.sum_le_length_nsmul _ (quota n m (q (rankInput m))) ?_) ?_
    · intro v hv
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp hv
      exact (h.signed c).trace.2.2.2.1
    · rw [List.length_map,smul_eq_mul]; exact Nat.mul_le_mul_right _ hl
  rw [quota,mul_add] at hw
  have hr : basicTable m (Marginal.bits x) (columns x log.trees).card ≤
      basicTable m (Marginal.bits x) (limit E x) := by
    rw [show log.trees = _ from h.result.master.records.1]
    exact h.result.master.finalLP.2
  have hc : log.coordinates ≤ limit E x * (2*(limit E x*m)) :=
    h.result.master.records.2.2.2.2.2
  have ho : resultSize (compute E basic x oracle) ≤ resultBound m (Marginal.bits x) :=
    h.result.master.output
  change (log.objectives.map w).sum + log.coordinates +
      basicTable m (Marginal.bits x) (columns x log.trees).card +
      resultSize (compute E basic x oracle) ≤ _
  simp only [resources]
  omega

theorem page_poly : Time.Poly (fun a => CutRoutine.workBound a a) := by
  unfold CutRoutine.workBound Page.pageBound
  repeat' first | exact Time.Poly.id | exact Time.Poly.const _ | apply Time.Poly.add | apply Time.Poly.mul

def fullBound (k : ℕ) (q f : ℕ → ℕ) (a : ℕ) :=
  envelope k q f a + masterLimit k a * (2*CutRoutine.workBound a a)

theorem full_poly (hf : Time.Poly f) (hq : Time.Poly q) (k : ℕ) :
    Time.Poly (fullBound k q f) :=
  (envelope_poly hf hq k).add
    ((((Time.Poly.id.add Time.Poly.id).add (.const 3)).pow k).mul
      ((Time.Poly.const 2).mul page_poly))

theorem full_le (hf : Time.Poly f) (hq : Time.Poly q)
    (h : Verified A F D lp E basic x q f) :
    totalWork A F D lp E basic x ≤ fullBound E.exponent q f (n+m+Marginal.bits x) := by
  have ht : limit E x ≤ masterLimit E.exponent (n+m+Marginal.bits x) := by
    unfold limit budget masterLimit
    exact Nat.pow_le_pow_left (by omega) _
  refine (work_le A F D lp E basic h).trans (Nat.add_le_add
    (resources_le hf (by omega) (by omega) (by omega) ht
      (hq.mono (rank_poly.mono (by omega)))) (Nat.mul_le_mul ht ?_))
  unfold CutRoutine.workBound Page.pageBound
  gcongr <;> omega

/-- Sections 1.3 and 1.4, with numerical solvers as external interfaces.
The exponent is independent of all graph data. In particular it precedes
the choice of a cost vector, the graph and the initial point. -/
theorem algorithm (hls : SpannerInput) (hf : 0 < Cf) (hq : Time.Poly q)
    (hlp : OutputBound lp f) :
    ∃ d Λ₀ : ℕ, 1 ≤ Λ₀ ∧ ∀ m (o : Oracles m), RankQueries o q →
      ∃ A : Half m Λ₀, A.queries = o.queries ∧ A.run = o.run ∧
      ∀ {n : ℕ} (G : Graph n m), 0 < n → ∀ (F : FaceRoutine G Cf)
        (x : QVector m), real x ∈ G.poly →
        Verified A F D lp E basic x q f ∧
        totalWork A F D lp E basic x ≤ (n+m+Marginal.bits x+2)^d := by
  obtain ⟨d,hd⟩ := (full_poly hlp.poly hq E.exponent).power_bound
  obtain ⟨Λ,hΛ,ha⟩ := half_exact hls
  refine ⟨d,Λ,hΛ,?_⟩
  intro m o ho
  obtain ⟨A,hQ,hr⟩ := ha m o
  refine ⟨A,hQ,hr,?_⟩
  intro n G hn F x hx
  have h := verified A F D lp E basic (q := q) hn hf hΛ hx
    (by rw [hQ]; exact rank_cap hq ho) hlp
  exact ⟨h,(full_le A F D lp E basic hlp.poly hq h).trans (hd _)⟩

end ThinTrees.CostLP
