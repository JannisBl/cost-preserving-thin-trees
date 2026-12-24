module

public import ThinTrees.Algorithms
public import ThinTrees.PrizeSolverWork

@[expose] public section

/-! # Charging the numerical solvers on signed and adaptive objectives

The solver contract applies to a single trace with the actual tests and
terminal outputs. This file sums the resulting bounds, first at one LP
optimum and then over the entire master transcript, including repetitions.
-/

noncomputable section
namespace ThinTrees.PrizeAlgorithm.SolverWork
open Marginal CostLP FaceAlgorithm

variable {n m Λ a d : ℕ} {Cf : ℝ} {G : Graph (n+1) m} {q j f : ℕ → ℕ}
  {o : Oracles m} {r : Rates} {A : Half m Λ} {F : FaceRoutine G Cf}
  {U : Procedures G Refined.width j} {W : ProposalCost G}
  {D : IntegerCut.Solver} {S : TableSolver f} {E : Ellipsoid} {basic : BasicLP}
  {x c : QVector m}

def bill (A : Half m Λ) (F : FaceRoutine G Cf) (o : Oracles m) (r : Rates)
    (x y p : QVector m) (η : ℚ) (oracle : Label m → Bool) (u : ℕ) :=
  let b := inputSize (n+1) x y p η
  let w := walk G (F.run x)
  let path := A.logSearch G w p y η oracle 0 (Nat.clog 2 m + 1)
  ∃ L, NumericalTrace A G w p η o oracle b path.2 L ∧
    ∃ (s : Minimization o r) (t : Ledger m), Contract s t b p η oracle L ∧
      u = aggregate L (fun e => e.glsLog o oracle p η) (t.charge r b) +
          aggregate L (fun e => e.dkvLog o oracle p η) t.terminal

theorem bill_le {y p : QVector m} {η : ℚ} {oracle : Label m → Bool} {u : ℕ}
    (h : bill A F o r x y p η oracle u) : u ≤ r.budget (inputSize (n+1) x y p η) := by
  obtain ⟨L,hL,s,t,ht,rfl⟩ := h
  exact (ht.total hL).2.2.1

/-- Charge the same primal point, prices and independence oracle used by
the signed procedure. -/
def signedBill (A : Half m Λ) (F : FaceRoutine G Cf) (D : IntegerCut.Solver)
    (S : TableSolver f) (o : Oracles m) (r : Rates) (x c : QVector m) (u : ℕ) :=
  let L := IntegerCut.routine D m
  let zp := S.lp.solve (L.build (n+1) G x).1 (cap x) c
  let test := (L.build (n+1) G zp.1).1.test Finset.univ
  bill A F o r zp.1 zp.1 zp.2 (1/2) test u

theorem signedBill_le {N Q b z u : ℕ} {T : Label m}
    (h : Signed A F (IntegerCut.routine D m) S.lp x c N Q b T)
    (hb : b ≤ z) (hu : signedBill A F D S o r x c u) :
    u ≤ r.budget (n+1+m+z+z+z+((1/2:ℚ).num.natAbs.size)+(1/2:ℚ).den.size+⌈(1/2:ℚ)⁻¹⌉₊+1) := by
  obtain ⟨_,hz,hp,_⟩ := h.solution
  have hz' := hz.trans hb
  have hp' := hp.trans hb
  refine (bill_le hu).trans (r.budget_poly.mono ?_)
  unfold inputSize
  gcongr

def single (f : ℕ → ℕ) (r : Rates) (a z : ℕ) := (z+2)^a + r.budget (signedInput f z)
def master (f : ℕ → ℕ) (r : Rates) (k d z : ℕ) :=
  (z+2)^d + masterLimit k z * r.budget (aggregateLimit f k z)

theorem single_poly (hf : Time.Poly f) (r : Rates) (a : ℕ) : Time.Poly (single f r a) := by
  have ht : Time.Poly (fun z => tableBound z z z z) := by
    unfold tableBound Formulation.rowBound
    repeat' first | exact Time.Poly.id | exact Time.Poly.const _ |
      apply Time.Poly.add | apply Time.Poly.mul
  have hw := hf.comp ht
  exact ((Time.Poly.id.add (.const 2)).pow a).add (r.budget_poly.comp
    (.add (.add (.add (.add (.add (.add (.add (.add .id .id) hw) hw) hw) (.const _))
      (.const _)) (.const _)) (.const 1)))

theorem master_poly (hf : Time.Poly f) (r : Rates) (k d : ℕ) : Time.Poly (master f r k d) := by
  have h : Time.Poly (masterLimit k) := ((Time.Poly.id.add .id).add (.const 3)).pow k
  have ht : Time.Poly (fun a => tableBound a a a (masterLimit k a+1)) := by
    unfold tableBound Formulation.rowBound
    repeat' first | exact h | exact Time.Poly.id | exact Time.Poly.const _ |
      apply Time.Poly.add | apply Time.Poly.mul
  have hw := hf.comp ht
  have ha : Time.Poly (aggregateLimit f k) :=
    .add (.add (.add (.add (.add (.add (.add (.add .id .id) hw) hw) hw) (.const _))
      (.const _)) (.const _)) (.const 1)
  exact ((Time.Poly.id.add (.const 2)).pow d).add (h.mul (r.budget_poly.comp ha))

theorem single_work (h : BoundedRun A F U W D S E basic o q a d)
    (hx : real x ∈ G.poly) {u : ℕ} (hu : signedBill A F D S o r x c u) :
    signedWork A F U W D S q x c + u ≤
      single f r a (n+1+m+Marginal.bits x+Marginal.bits c) := by
  obtain ⟨_,hv,hs,_⟩ := h.joint x hx
  let z := n+1+m+Marginal.bits x+Marginal.bits c
  have hn : n+1 ≤ z := by unfold z; omega
  have hm : m ≤ z := by unfold z; omega
  have ht : tableBound (n+1) m (Marginal.bits x) (Marginal.bits c) ≤ tableBound z z z z := by
    have : Marginal.bits x ≤ z := by unfold z; omega
    have : Marginal.bits c ≤ z := by unfold z; omega
    unfold tableBound Formulation.rowBound
    gcongr
  refine Nat.add_le_add (hs c).2 ((signedBill_le (hv.signed c).signed (S.poly.mono ht) hu).trans
    (r.budget_poly.mono ?_))
  change _ ≤ signedInput f z
  unfold signedInput
  dsimp only
  gcongr

theorem master_work (h : BoundedRun A F U W D S E basic o q a d)
    (hx : real x ∈ G.poly) (r : Rates) (u : QVector m → ℕ) :
    let costs := (traced E x (controller A F D S.lp x) (limit E x)).objectives
    (∀ c ∈ costs, signedBill A F D S o r x c (u c)) →
    actualMasterWork A F U W D S E basic q x + (costs.map u).sum ≤
      master f r E.exponent d (n+1+m+Marginal.bits x) := by
  intro costs hu
  obtain ⟨_,hv,_,hd⟩ := h.joint x hx
  let z := n+1+m+Marginal.bits x
  have hn : n+1 ≤ z := by unfold z; omega
  have hm : m ≤ z := by unfold z; omega
  have he : Marginal.bits x ≤ z := by unfold z; omega
  have hl : limit E x ≤ masterLimit E.exponent z := by
    unfold limit Marginal.budget masterLimit
    exact Nat.pow_le_pow_left (by omega) _
  have ht : tableBound (n+1) m (Marginal.bits x) (limit E x+1) ≤
      tableBound z z z (masterLimit E.exponent z+1) := by
    unfold tableBound Formulation.rowBound
    gcongr
  refine Nat.add_le_add hd ((Refined.Proposal.sum_map_le costs
    (r := r.budget (aggregateLimit f E.exponent z)) ?_).trans
      (Nat.mul_le_mul_right _ (hv.result.master.records.2.2.1.trans hl)))
  intro c hc
  refine (signedBill_le (hv.result.every c hc) (S.poly.mono ht) (hu c hc)).trans
    (r.budget_poly.mono ?_)
  unfold aggregateLimit
  dsimp only
  gcongr

end ThinTrees.PrizeAlgorithm.SolverWork
