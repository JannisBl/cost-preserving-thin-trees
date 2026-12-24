module

public import ThinTrees.LibrarySize
public import ThinTrees.EllipsoidTrace

@[expose] public section

/-! Both numerical controllers as query trees on the actual transcript.
The bound includes the work of replaying earlier centers, in units of
local oracle calls. Each recorded answer agrees with the procedure
used by the halving step. -/

noncomputable section
namespace ThinTrees.PrizeAlgorithm
open Optimization Marginal Midpoint MoveSearch
open Midpoint.SDP.Ellipsoid
open scoped Classical

def thresholdInputBound (b : ℕ) :=
  dimension (levelBound b) + (levelBound b + 1) + (totalWidth b + 1)

theorem thresholdInputBound_poly : Time.Poly thresholdInputBound :=
  (totalDimension_poly.add (level_poly.add (.const 1))).add (totalWidth_poly.add (.const 1))

def thresholdQueries (b : ℕ) :=
  (SmoothedSDP.Ellipsoid.steps (thresholdInputBound b) (Threshold.bound (thresholdInputBound b)) + 1)^2

def terminalQueries (b : ℕ) := EllipsoidTrace.terminalBound (terminalInputBound b)

def controllerBound (b : ℕ) := totalGLS b * thresholdQueries b + trialCount b * terminalQueries b

theorem controllerBound_poly : Time.Poly controllerBound :=
  (totalGLS_poly.mul (EllipsoidTrace.thresholdBound_poly.comp thresholdInputBound_poly)).add
    (trial_poly.mul (EllipsoidTrace.terminalBound_poly.comp terminalInputBound_poly))

private theorem same_test {I : Type} [Fintype I] {u v : DecidableEq I}
    (o : Threshold.Oracle I) (B : ℕ) :
    @Threshold.test I _ u o B = @Threshold.test I _ v o B := by
  rw [Subsingleton.elim u v]

section OneCall

variable {m : ℕ} {J D : Type} [Fintype J] [Fintype D] {O : Label m}
    (P : Program (↥O × Bool) ↥O J D)

def testLog (ε : ℚ) (x : TestCall m) :=
  let A := Program.Chart.K ↥O J D
  let B := Threshold.precision ε x.2.2.2 (Fintype.card A)
  let o := (verifiedSolvers m).check P x.1.1 x.1.2 x.2.1 x.2.2.1
  let tree := EllipsoidTrace.threshold A B
  (tree.run o,(tree.logQueries o).length)

theorem testLog_answer (ε : ℚ) (he : (ε:ℝ) = P.ε) (x : TestCall m) :
    (testLog P ε x).1 = gsOracle ((libraryOracles m).tests P x.1.1 x.1.2) x.2 := by
  change _ = (verifiedSolvers m).tests P x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2
  have h : Nonempty (Fintype J × Fintype D) := ⟨inferInstance,inferInstance⟩
  have hr : Function.invFun (fun q : ℚ => (q:ℝ)) P.ε = ε := by
    rw [← he,Function.leftInverse_invFun (Rat.cast_injective (α := ℝ))]
  unfold LocalSolvers.tests
  rw [dite_eq_left h,hr]
  have hj : h.some.1 = (inferInstance : Fintype J) := Subsingleton.elim _ _
  have hd : h.some.2 = (inferInstance : Fintype D) := Subsingleton.elim _ _
  rw [hj,hd]
  simp only [testLog, EllipsoidTrace.threshold_run, Threshold.execute]
  exact same_test _ _

def deletionLog (g : ↥O × Bool) (q : Label m × ℚ) :=
  let σ := signs O q.1
  let B := exponent (↥O × Bool) ↥O (rational P.C) q.2
  let o := SDP.Ellipsoid.oracle P σ g
  let tree := EllipsoidTrace.terminal (prices P σ) B (SDP.Ellipsoid.start σ)
  (answer σ (tree.run o),(tree.logQueries o).length)

omit [Fintype J] [Fintype D] in
theorem deletionLog_answer (g : ↥O × Bool) (hg : ground? P = some g) (q : Label m × ℚ) :
    (deletionLog P g q).1 = (libraryOracles m).solve P q.1 q.2 := by
  change _ = SDP.Ellipsoid.solve P (signs O q.1) q.2
  rw [SDP.Ellipsoid.solve,hg]
  simp only [deletionLog,EllipsoidTrace.terminal_run,solution]

end OneCall

variable {m n b Λ : ℕ} {p : QVector m} {η : ℚ} {G : Graph n m} {w : List (Fin n)}
    {A : Half m Λ} {oracle : Label m → Bool} {calls : List (Call m)}
    {L : List (Numerical m)} {e : Numerical m}

/-- The same program and ground suffice for every query of one
halving call, including both the bisections and the final deletion. -/
theorem NumericalTrace.controllers
    (h : NumericalTrace A G w p η (libraryOracles m) oracle b calls L)
    (he : e ∈ L) :
    let O := oddSet e.c.state
    let ε := accuracy η e.c.level
    ∃ (J D : Type) (_ : Fintype J) (_ : Fintype D)
      (P : Program (↥O × Bool) ↥O J D) (g : ↥O × Bool),
      e.cfg.tests = (libraryOracles m).tests P ∧ e.cfg.solve = (libraryOracles m).solve P ∧
      (∀ x ∈ e.glsLog (libraryOracles m) oracle p η,
        (testLog P ε x).1 = e.cfg.testOracle x ∧ (testLog P ε x).2 ≤ thresholdQueries b) ∧
      (∀ q ∈ e.dkvLog (libraryOracles m) oracle p η,
        (deletionLog P g q).1 = e.cfg.solve q.1 q.2 ∧ (deletionLog P g q).2 ≤ terminalQueries b) := by
  intro O ε
  obtain ⟨valid,orig⟩ := h.original e he
  obtain ⟨J,D,fj,fd,P,ord,hs,hex,hC,_,_,_,_,_,hp,hε,_,_,_,ht,hd⟩ := orig
  have hc := valid.bounds.coefficients hs hex hε hC hp
  obtain ⟨i,hi⟩ := valid.odd
  obtain ⟨g,hg⟩ := ground_some P (⟨i,hi⟩,false)
  refine ⟨J,D,fj,fd,P,g,ht,hd,?_,?_⟩
  · intro x hx
    refine ⟨by rw [Parameters.testOracle,ht]; exact testLog_answer P ε hε x,?_⟩
    have hdim := hc.count.coordinates
    rw [← variable_count] at hdim
    have hw := width_of_bits (h.gls_size x (List.mem_flatMap.mpr ⟨e,he,hx⟩)).2.2
    have ha := width_of_bits valid.bounds.eps
    have di : Fintype.card (Program.Chart.K ↥O J D) ≤ thresholdInputBound b :=
      hdim.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    apply EllipsoidTrace.threshold_bound ((verifiedSolvers m).check P x.1.1 x.1.2 x.2.1 x.2.2.1) ε x.2.2.2 di
    · exact ha.trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
    exact hw.trans (Nat.le_add_left _ _)
  intro q hq
  refine ⟨by rw [hd]; exact deletionLog_answer P g hg q,?_⟩
  obtain ⟨c,hc',hwork⟩ := hc.coeff
  have hw := width_of_bits (h.dkv_size q (List.mem_flatMap.mpr ⟨e,he,hq⟩))
  have hsize : size (↥O × Bool) ↥O (rational P.C) q.2 ≤ terminalInputBound b := by
    have heq : rational P.C = c := Rat.cast_injective (α := ℝ) ((rational_eq hc').trans hc'.symm)
    have hr : Threshold.width c ≤ coefficientWork (levelBound b) + 1 :=
      width_of_bits (hwork.bits.mono (by unfold coefficientWork; omega))
    have hO : Fintype.card ↥O ≤ levelBound b := hc.count.symbols
    unfold size terminalInputBound
    rw [Fintype.card_prod,Fintype.card_bool,heq]
    omega
  exact (EllipsoidTrace.terminal_calls (SDP.Ellipsoid.oracle P (signs O q.1) g)
    (prices P (signs O q.1)) (SDP.Ellipsoid.start (signs O q.1)) (rational P.C) q.2).trans
    (EllipsoidTrace.terminalBound_poly.mono hsize)

/-- In each halving call use the actual numerical program to compute
both counts. A single record covers every tolerance and objective
queried at this stage. -/
def Recorded (e : Numerical m) (p : QVector m) (η : ℚ) (oracle : Label m → Bool)
    (a : TestCall m → ℕ) (d : Label m × ℚ → ℕ) : Prop :=
  let O := oddSet e.c.state
  let ε := accuracy η e.c.level
  ∃ (J D : Type) (_ : Fintype J) (_ : Fintype D)
      (P : Program (↥O × Bool) ↥O J D) (g : ↥O × Bool),
      e.cfg.tests = (libraryOracles m).tests P ∧ e.cfg.solve = (libraryOracles m).solve P ∧
      (∀ x ∈ e.glsLog (libraryOracles m) oracle p η,
        testLog P ε x = (e.cfg.testOracle x,a x)) ∧
      (∀ q ∈ e.dkvLog (libraryOracles m) oracle p η,
        deletionLog P g q = (e.cfg.solve q.1 q.2,d q))

open SolverWork (aggregate aggregate_bound)

/-- Total number of local separation calls, summed with multiplicity
over the adaptive list of prize queries. -/
theorem NumericalTrace.controller_total
    (h : NumericalTrace A G w p η (libraryOracles m) oracle b calls L) :
    ∃ (a : Numerical m → TestCall m → ℕ) (d : Numerical m → Label m × ℚ → ℕ),
      (∀ e ∈ L, Recorded e p η oracle (a e) (d e)) ∧
      aggregate L (fun e => e.glsLog (libraryOracles m) oracle p η) a +
        aggregate L (fun e => e.dkvLog (libraryOracles m) oracle p η) d ≤ controllerBound b := by
  have record (e : Numerical m) :
      ∃ (a : TestCall m → ℕ) (d : Label m × ℚ → ℕ), e ∈ L →
        Recorded e p η oracle a d ∧
        (∀ x ∈ e.glsLog (libraryOracles m) oracle p η, a x ≤ thresholdQueries b) ∧
        (∀ q ∈ e.dkvLog (libraryOracles m) oracle p η, d q ≤ terminalQueries b) := by
    by_cases he : e ∈ L
    · obtain ⟨J,D,fj,fd,P,g,ht,hd,ha,hb⟩ := h.controllers he
      refine ⟨fun x => (testLog P (accuracy η e.c.level) x).2,
        fun q => (deletionLog P g q).2, fun _ => ⟨⟨J,D,fj,fd,P,g,ht,hd,?_,?_⟩,
        fun x hx => (ha x hx).2,fun q hq => (hb q hq).2⟩⟩
      · exact fun x hx => Prod.ext (ha x hx).1 rfl
      exact fun q hq => Prod.ext (hb q hq).1 rfl
    exact ⟨fun _ => 0,fun _ => 0,fun hem => (he hem).elim⟩
  choose a d hac using record
  exact ⟨a,d,fun e he => (hac e he).1,Nat.add_le_add
    (aggregate_bound h.gls (fun e he => (hac e he).2.1))
    (aggregate_bound h.dkv (fun e he => (hac e he).2.2))⟩

end ThinTrees.PrizeAlgorithm
