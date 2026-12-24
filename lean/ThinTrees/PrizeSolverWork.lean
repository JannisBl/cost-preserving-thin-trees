module

public import ThinTrees.PrizeRadii
public import ThinTrees.OptTimeGradient

@[expose] public section

/-! # Numerical work along the adaptive prize transcript

The solver contracts expose central-cut progress, roundoff and overhead,
the integer minimizer's query plan, and dKV work and answer size. The
numbers of centers and of determinant requests are derived here. Each
entropy pass runs the actual adaptive bin loop, including its retest.
The arithmetic charge separates the determinant evaluation from the
bounded rational score, as in `Optimization.valueWork`.
-/

namespace ThinTrees.PrizeAlgorithm.SolverWork
open Optimization Marginal Midpoint MoveSearch Midpoint.Program

/-- Uniform polynomials of the supplied numerical routines. -/
structure Rates where
  progress : ℕ → ℕ
  roundoff : ℕ → ℕ
  overhead : ℕ → ℕ
  sfm : ℕ → ℕ
  determinant : ℕ → ℕ
  terminal : ℕ → ℕ
  pos : ∀ n, 0 < progress n
  progress_poly : Time.Poly progress
  roundoff_poly : Time.Poly roundoff
  overhead_poly : Time.Poly overhead
  sfm_poly : Time.Poly sfm
  det_poly : Time.Poly determinant
  terminal_poly : Time.Poly terminal

def extent (b : ℕ) :=
  levelBound b + dimension (levelBound b) + coefficientWork (levelBound b) +
  totalWidth b + glsVolume (levelBound b) + terminalSize b + terminalWidth b +
  dkvBits (levelBound b) + dkvVolume (levelBound b)

theorem extent_poly : Time.Poly extent := by
  let h := (level_poly.add totalDimension_poly).add (coefficient_poly.comp level_poly)
  let t := ((h.add totalWidth_poly).add (glsVolume_poly.comp level_poly)).add terminalSize_poly
  exact ((t.add terminalWidth_poly).add (dkvBits_poly.comp level_poly)).add
    (dkvVolume_poly.comp level_poly)

theorem bins_poly : Time.Poly scaleBound := by
  unfold scaleBound prizeWidth
  repeat' first | exact Time.Poly.id | exact Time.Poly.const _ | apply Time.Poly.pow |
    apply Time.Poly.add | apply Time.Poly.mul

namespace Rates

variable (r : Rates)

def width (b : ℕ) := totalWidth b + r.roundoff (extent b)
def plane (b : ℕ) := directionBits (levelBound b) (r.width b)
def perPass (b : ℕ) := passQueries r.sfm (scaleBound (levelBound b)) (levelBound b) (r.width b)
def centers (b : ℕ) := updates r.progress b + 1
def requests (b : ℕ) := r.centers b * r.perPass b
def allRequests (b : ℕ) := totalGLS b * r.requests b
def detCost (b : ℕ) := r.determinant (2*levelBound b + r.width b + 1)
def perValue (b : ℕ) := valueWork (levelBound b) (r.width b) + r.detCost b
def perStep (b : ℕ) :=
  r.overhead (extent b + r.width b + r.plane b + scoreBits (levelBound b) (r.width b)) +
  ((2*levelBound b)^2 + 1) * r.detCost b
def glsWork (b : ℕ) := (r.centers b + 1)*r.perStep b + r.requests b*r.perValue b
def answerWidth (b : ℕ) := r.terminal (extent b)
def budget (b : ℕ) := totalGLS b * r.glsWork b + trialCount b * r.answerWidth b

theorem width_poly : Time.Poly r.width := totalWidth_poly.add (r.roundoff_poly.comp extent_poly)
theorem plane_poly : Time.Poly r.plane := direction_poly level_poly r.width_poly
theorem perPass_poly : Time.Poly r.perPass :=
  passQueries_poly r.sfm_poly (bins_poly.comp level_poly) level_poly r.width_poly
theorem centers_poly : Time.Poly r.centers := (updates_poly r.progress_poly).add (.const 1)
theorem requests_poly : Time.Poly r.requests := r.centers_poly.mul r.perPass_poly
theorem allRequests_poly : Time.Poly r.allRequests := totalGLS_poly.mul r.requests_poly
theorem detCost_poly : Time.Poly r.detCost :=
  r.det_poly.comp ((((Time.Poly.const 2).mul level_poly).add r.width_poly).add (.const 1))
theorem perValue_poly : Time.Poly r.perValue :=
  (value_poly level_poly r.width_poly).add r.detCost_poly
theorem perStep_poly : Time.Poly r.perStep :=
  (r.overhead_poly.comp (((extent_poly.add r.width_poly).add r.plane_poly).add
    (scoreBits_poly level_poly r.width_poly))).add
    (((((Time.Poly.const 2).mul level_poly).pow 2).add (.const 1)).mul r.detCost_poly)
theorem glsWork_poly : Time.Poly r.glsWork :=
  ((r.centers_poly.add (.const 1)).mul r.perStep_poly).add
    (r.requests_poly.mul r.perValue_poly)
theorem answerWidth_poly : Time.Poly r.answerWidth := r.terminal_poly.comp extent_poly
theorem budget_poly : Time.Poly r.budget :=
  (totalGLS_poly.mul r.glsWork_poly).add (trial_poly.mul r.answerWidth_poly)

end Rates

variable {m b : ℕ} {O : Label m} {o : Oracles m} {r : Rates}
  {G D : Type} {P : Program (↥O × Bool) ↥O G D} {x : TestCall m}

/-- A center reaching the entropy stage, after the explicit tests. -/
structure Center (O : Label m) (G D : Type) where
  X : Point (↥O × Bool) ↥O G D
  K : D → Matrix (↥O × Bool) (↥O × Bool) ℚ
  z : D → ↥O → ℚ

structure Center.Valid (C : Center O G D) (P : Program (↥O × Bool) ↥O G D)
    (x : TestCall m) (w : ℕ) : Prop where
  explicit : P.Explicit (signs O x.1.2) (free O x.1.1) C.X
  km (j) : C.X.K j = realMatrix (C.K j)
  zv (j) : C.X.z j = fun i => (C.z j i : ℝ)
  kbits (j i k) : Bits w (C.K j i k)
  zbits (j i) : Bits w (C.z j i)

/-- Actual value oracle, including bounded rational searches. -/
def Center.oracle (C : Center O G D) (x : TestCall m) (w : ℕ) :=
  boundedOracle w C.K C.z (free O x.1.1) x.2.2.1

/-- Each step rejected by an explicit test has no entropy queries. -/
def queries (tree : EntropyMin ↥O) (js : List D) (x : TestCall m) (w : ℕ)
    (step : Option (Center O G D)) :=
  match step with
  | none => 0
  | some C => ((entropyPlan tree js).logQueries (C.oracle x w)).length

def accepts (tree : EntropyMin ↥O) (js : List D) (x : TestCall m) (w : ℕ)
    (step : Option (Center O G D)) :=
  match step with
  | none => false
  | some C => ((entropyPlan tree js).run (C.oracle x w)).isNone

structure Minimization (o : Oracles m) (r : Rates) where
  plan : ∀ O : Label m, EntropyMin ↥O
  computes (O : Label m) : (plan O).run = o.minimize O
  bound (O : Label m) : SFMQueries (plan O).logQueries r.sfm

theorem Minimization.correct (s : Minimization o r) (O : Label m) :
    Minimizer ↥O (s.plan O).run := by
  rw [s.computes]
  exact o.entropy_min O

private theorem pass_mono {a c d v w : ℕ} (h : a ≤ c) (h' : d ≤ v) :
    passQueries r.sfm a d w ≤ passQueries r.sfm c v w :=
  Nat.mul_le_mul h (Nat.add_le_add_right
    (r.sfm_poly.mono (Nat.add_le_add_right
      (Nat.add_le_add h' ((scoreBits_poly Time.Poly.id (.const w)).mono h')) 1)) 1)

variable {C : Center O G D}

theorem Center.Valid.pass (s : Minimization o r) (hd : P.Data (signs O x.1.2))
    (hc : C.Valid P x (r.width b)) (hw : Bits (totalWidth b) x.2.2.1)
    (hp : 0 < x.2.2.1) (hn : Fintype.card ↥O ≤ levelBound b)
    {js : List D} (hj : js.length ≤ scaleBound (levelBound b)) :
    queries (s.plan O) js x (r.width b) (some C) ≤ r.perPass b := by
  have hu := hd.entropyPlan_cost (s.plan O) (s.bound O) hc.explicit hc.km hc.zv
    hc.kbits hc.zbits (hw.mono (Nat.le_add_right _ _)) hp (s.correct O) js
  rw [queries,Plan.log_length]
  exact hu.1.trans (pass_mono hj hn)

/-- Rational separating directions at every possible violated set. -/
theorem Center.Valid.directions (hc : C.Valid P x (r.width b))
    (hn : Fintype.card ↥O ≤ levelBound b) (j : D) (F : Finset ↥O) :
    let u := P.endpoints F
    ∃ (a : Matrix (↥F × Bool) (↥F × Bool) ℚ) (c : ↥O → ℚ),
      (∀ i k, Bits (r.plane b) (a i k)) ∧ (∀ e, Bits (r.plane b) (c e)) ∧
      ∀ Y, P.entropyPlane (free O x.1.1) C.X j F Y =
        (∑ i, ∑ k, (a i k:ℝ) * Y.K j (u k) (u i)) -
          ∑ e ∈ F ∩ free O x.1.1, (c e:ℝ) * Y.z j e := by
  obtain ⟨a,c,ha,hc',h⟩ := P.entropyPlane_bits (free O x.1.1) F j
    (hc.km j) (hc.zv j) (hc.kbits j) (hc.zbits j) (hc.explicit.psd j)
  have he := (direction_poly Time.Poly.id (.const (r.width b))).mono hn
  exact ⟨a,c,fun i k => (ha i k).mono he,fun i => (hc' i).mono he,h⟩

structure Ledger (m : ℕ) where
  centers : Numerical m → TestCall m → ℕ
  requests : Numerical m → TestCall m → ℕ
  extra : Numerical m → TestCall m → ℕ
  terminal : Numerical m → Label m × ℚ → ℕ

variable {t : Ledger m} {s : Minimization o r} {e : Numerical m}
  {η : ℚ} {p : QVector m} {oracle : Label m → Bool} {L : List (Numerical m)}

/-- A receipt for one central-cut call. The log-volume comparison is only
required between consecutive queries. The last center can be accepted.
An explicit rejection is recorded as `none`, never as an entropy pass. -/
structure Central (s : Minimization o r) (t : Ledger m) (b : ℕ) (η : ℚ)
    (e : Numerical m) (x : TestCall m) {G D : Type} [Fintype G] [Fintype D]
    (P : Program (↥(oddSet e.c.state) × Bool) ↥(oddSet e.c.state) G D) where
  js : List D
  all : ∀ j, j ∈ js
  once : js.Nodup
  log : List (Option (Center (oddSet e.c.state) G D))
  valid : ∀ C, some C ∈ log → C.Valid P x (r.width b)
  answer : log.any (accepts (s.plan (oddSet e.c.state)) js x (r.width b)) = e.cfg.testOracle x
  count : t.centers e x = log.length
  evaluations : t.requests e x =
    (log.map (queries (s.plan (oddSet e.c.state)) js x (r.width b))).sum
  /-- Solver work excluding value evaluations, including initialization,
  explicit tests, SFM overhead, central updates and the direction. -/
  overhead : t.extra e x ≤ (log.length + 1) * r.perStep b
  d : ℕ
  retained : d ≤ Fintype.card (Variable ↥(oddSet e.c.state) G D)
  volume : ℕ → ℝ
  initial : volume 0 ≤ Real.log (((glsOuter (accuracy η e.c.level) d : ℝ) / x.2.2.2)^d)
  live : ∀ i < log.length, 0 ≤ volume i
  progress : ∀ i, i+1 < log.length →
    volume (i+1) ≤ volume i - 1 / (r.progress (dimension (levelBound b)) : ℝ)

/-- Cost promises for the external solvers on precisely the entered
instances. The size, positivity and input format premises are proved
from the numerical transcript before these promises are used. -/
structure Contract (s : Minimization o r) (t : Ledger m) (b : ℕ) (p : QVector m)
    (η : ℚ) (oracle : Label m → Bool) (L : List (Numerical m)) : Prop where
  gls : ∀ e ∈ L, ∀ x ∈ e.glsLog o oracle p η,
    let O := oddSet e.c.state
    ∀ {G D : Type} [Fintype G] [Fintype D] (P : Program (↥O × Bool) ↥O G D)
      (ord : Active.Order O), P.RootSetup ord → RationalData P →
      Coefficients P p (accuracy η e.c.level) (levelBound b) →
      e.cfg.tests = o.tests P → SmallQuery (levelBound b) x.2 →
      0 < x.2.2.1 → 0 < x.2.2.2 → Nonempty (Central s t b η e x P)
  dkv : ∀ e ∈ L, ∀ q ∈ e.dkvLog o oracle p η,
    let O := oddSet e.c.state
    let Z := e.cfg.solve q.1 q.2
    ∀ {G D : Type} [Fintype G] [Fintype D] (P : Program (↥O × Bool) ↥O G D),
      Coefficients P p (accuracy η e.c.level) (levelBound b) →
      e.cfg.solve = o.solve P → Fintype.card (DeletionCoordinate O) ≤ terminalSize b →
      Bits (terminalWidth b) q.2 → 0 < q.2 →
      (∃ a R : ℚ, (a:ℝ) = SDP.innerRadius (↥O × Bool) ∧ (R:ℝ) = SDP.outerRadius P ∧
        0 < a ∧ 0 < R ∧ Bits (dkvBits (levelBound b)) a ∧ Bits (dkvBits (levelBound b)) R ∧
        ∀ d ≤ terminalSize (levelBound b), Real.log (((R:ℝ)/a)^d) ≤ dkvVolume (levelBound b)) →
      t.terminal e q ≤ r.answerWidth b ∧
      (∀ i, Bits (r.answerWidth b) (Z.d i)) ∧ (∀ i, Bits (r.answerWidth b) (Z.α i))

private theorem sum_bound {A : Type} (f : A → ℕ) (l : List A) {k : ℕ}
    (h : ∀ i ∈ l, f i ≤ k) : (l.map f).sum ≤ l.length*k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm _ k]
    exact Nat.add_le_add (h a List.mem_cons_self) (ih fun i hi => h i (List.mem_cons_of_mem _ hi))

variable {n Λ₀ : ℕ} {A : Half m Λ₀} {graph : Graph n m} {w : List (Fin n)}
  {calls : List (Call m)}

private theorem tolerance (h : NumericalTrace A graph w p η o oracle b calls L)
    (he : e ∈ L) (hx : x ∈ e.glsLog o oracle p η) : 0 < x.2.2.1 := by
  obtain ⟨valid,orig⟩ := h.original e he
  obtain ⟨G',D,fg,fd,P,ord,_,_,_,_,_,_,_,_,_,_,_,hm,_,_,_⟩ := orig
  have hM : 0 < e.cfg.M := by
    have hu : 1 ≤ e.cfg.M := by
      exact_mod_cast (show 1 ≤ (e.cfg.M:ℝ) by rw [hm]; exact Program.one_le_M)
    linarith
  have hε : 0 < accuracy η e.c.level := by exact_mod_cast valid.inputs.2.2.2.2.1
  have hn := Finset.card_pos.mpr valid.odd
  suffices ∀ q ∈ e.glsLog o oracle p η, 0 < q.2.2.1 from this x hx
  apply Plan.log_translate
  intro a q hq
  simp only [Parameters.potentialPlan,Plan.log_bind,Plan.logQueries,List.append_nil,
    Plan.log_tagQuery] at hq
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hq
  simp only [gsOptimize,Plan.log_bind,Plan.logQueries,List.append_nil] at hv
  have hh := gsPass_parameters _ _ v hv
  dsimp only
  rw [hh]
  positivity

def Ledger.charge (t : Ledger m) (r : Rates) (b : ℕ) (e : Numerical m) (x : TestCall m) :=
  t.extra e x + t.requests e x * r.perValue b

set_option maxHeartbeats 800000 in
theorem Contract.gls_bound (hc : Contract s t b p η oracle L)
    (h : NumericalTrace A graph w p η o oracle b calls L)
    (he : e ∈ L) (hx : x ∈ e.glsLog o oracle p η) :
    t.centers e x ≤ r.centers b ∧ t.requests e x ≤ r.requests b ∧
    t.charge r b e x ≤ r.glsWork b := by
  obtain ⟨valid,orig⟩ := h.original e he
  obtain ⟨G',D',fg,fd,P,ord,hs,hex,hC,_,hl,hr,_,_,hp,hε,hRat,_,_,ht,_⟩ := orig
  have hcoef := valid.bounds.coefficients hs hex hε hC hp
  have hd : P.Data (signs (oddSet e.c.state) x.1.2) := by
    refine ⟨hs.eps_le,?_,hs.grid_max,hs.bin_pos,hl,hr,?_⟩
    · intro i
      refine ⟨hs.prizes i,?_⟩
      rw [← hs.normalized]
      exact Finset.single_le_sum (fun i _ => P.prize_nn i) (Finset.mem_univ _)
    · intro i
      unfold signs
      split <;> simp
  have hw := h.gls_size x (List.mem_flatMap.mpr ⟨e,he,hx⟩)
  have hω := tolerance h he hx
  obtain ⟨R⟩ := hc.gls e he x hx P ord hs hRat hcoef ht hw hω (h.target_pos he hx)
  have hdim : R.d ≤ dimension (levelBound b) := by
    refine R.retained.trans ?_
    rw [variable_count]
    exact hcoef.count.coordinates
  have hsteps : R.log.length ≤ r.centers b := by
    by_contra! hlt
    change updates r.progress b + 1 < R.log.length at hlt
    have hv := h.stop he hx hdim r.progress (r.pos _) R.volume R.initial
      (fun i hi => R.progress i (Nat.lt_trans (Nat.succ_lt_succ hi) hlt))
    exact hv.not_ge (R.live _ (Nat.lt_trans (Nat.lt_succ_self _) hlt))
  have hj := R.once.length_le_card.trans hcoef.count.bins
  have hreq : t.requests e x ≤ r.requests b := by
    rw [R.evaluations]
    refine (sum_bound _ _ (k := r.perPass b) ?_).trans (Nat.mul_le_mul_right _ hsteps)
    intro step hs'
    cases step with
    | none => exact Nat.zero_le _
    | some C => exact (R.valid C hs').pass s hd hw.2.1 hω hcoef.count.symbols hj
  exact ⟨R.count.le.trans hsteps, hreq,
    Nat.add_le_add (R.overhead.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ hsteps)))
      (Nat.mul_le_mul_right _ hreq)⟩

theorem Contract.dkv_bound (hc : Contract s t b p η oracle L)
    (h : NumericalTrace A graph w p η o oracle b calls L)
    (he : e ∈ L) {q : Label m × ℚ} (hq : q ∈ e.dkvLog o oracle p η) :
    let Z := e.cfg.solve q.1 q.2
    t.terminal e q ≤ r.answerWidth b ∧
    (∀ i, Bits (r.answerWidth b) (Z.d i)) ∧ (∀ i, Bits (r.answerWidth b) (Z.α i)) := by
  obtain ⟨J,D,fj,fd,P,_,hs,hcoef,_,_,hr⟩ := h.radii he
  have hw := h.dkv_size q (List.mem_flatMap.mpr ⟨e,he,hq⟩)
  have hp : 0 < q.2 := by
    have hε : 0 < accuracy η e.c.level := by exact_mod_cast (h.original e he).1.inputs.2.2.2.2.1
    simp only [Numerical.dkvLog,Numerical.terminal,Parameters.terminalPlan,
      Plan.logQueries,List.mem_singleton] at hq
    subst q
    dsimp only
    positivity
  exact hc.dkv e he q hq P hcoef hs (h.coordinates e he) hw hp
    (hr (signs (oddSet e.c.state) q.1)).2.2

def aggregate {E X : Type} (L : List E) (log : E → List X) (cost : E → X → ℕ) :=
  (L.map fun e => ((log e).map (cost e)).sum).sum

theorem aggregate_bound {E X : Type} {L : List E} {log : E → List X} {cost : E → X → ℕ}
    {k n : ℕ} (hn : (L.flatMap log).length ≤ n)
    (h : ∀ e ∈ L, ∀ x ∈ log e, cost e x ≤ k) :
    aggregate L log cost ≤ n*k := by
  apply le_trans _ (Nat.mul_le_mul_right k hn)
  clear hn
  induction L with
  | nil => simp [aggregate]
  | cons e L ih =>
    rw [List.flatMap_cons,List.length_append,Nat.add_mul]
    exact Nat.add_le_add (sum_bound _ _ (h e List.mem_cons_self))
      (ih fun i hi => h i (List.mem_cons_of_mem _ hi))

/-- Totals for the complete adaptive execution. In the second inequality,
every single query is a call of `boundedOracle` in the bin loop, including
the extra query on the returned minimizer. The fourth component concerns
the coordinates of the actual rational SDP outputs used for rounding. -/
theorem Contract.total (hc : Contract s t b p η oracle L)
    (h : NumericalTrace A graph w p η o oracle b calls L) :
    let gls := fun e : Numerical m => e.glsLog o oracle p η
    let dkv := fun e : Numerical m => e.dkvLog o oracle p η
    aggregate L gls t.centers ≤ totalGLS b * r.centers b ∧
    aggregate L gls t.requests ≤ r.allRequests b ∧
    aggregate L gls (t.charge r b) + aggregate L dkv t.terminal ≤ r.budget b ∧
    ∀ e ∈ L, ∀ q ∈ dkv e,
      let Z := e.cfg.solve q.1 q.2
      (∀ i, Bits (r.answerWidth b) (Z.d i)) ∧ (∀ i, Bits (r.answerWidth b) (Z.α i)) := by
  intro gls dkv
  refine ⟨aggregate_bound h.gls (fun _ he _ hx => (hc.gls_bound h he hx).1),
    aggregate_bound h.gls (fun _ he _ hx => (hc.gls_bound h he hx).2.1),
    Nat.add_le_add (aggregate_bound h.gls (fun _ he _ hx => (hc.gls_bound h he hx).2.2))
      (aggregate_bound h.dkv (fun _ he _ hq => (hc.dkv_bound h he hq).1)),?_⟩
  exact fun _ he _ hq => (hc.dkv_bound h he hq).2

end ThinTrees.PrizeAlgorithm.SolverWork
