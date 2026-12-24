module

public import ThinTrees.SigningTimePruneBits
public import ThinTrees.SigningTimeSitesCost
public import ThinTrees.SiteTailsAt
public import ThinTrees.SiteReplacement
public import ThinTrees.FormSeriesBound
public import ThinTrees.FormTimeAlgorithm

@[expose] public section

/-! # Cost of a proposal with adaptive restarts

One initial decomposition suffices. For each visited decomposition,
charge the orientations once and every issued Taylor test, including a
final test which triggers a split or a stop. If the triangle test fails,
there need be no center or demand computation. Only a completed history
can be sent to pruning.

The plan can be instantiated with the lists visited by a controller.
The global hypotheses concern the number of visits and splits and the
validity of the history prefixes. Bounds on the cost of each algorithm
are derived here from its corresponding procedure.
-/

noncomputable section
namespace ThinTrees.Refined
open Finset Form

def panelBudget (z : ℕ) :=
  perQuery z + (Form.Prices.Center.totalBound z + testCount z)

def attemptBudget (q : ℕ → ℕ) (z : ℕ) :=
  z * tailQuota z z (q z) + roundLimit z z * panelBudget z

def proposalBudget (q : ℕ → ℕ) (z : ℕ) :=
  siteBound z + (z+1) * attemptBudget q z +
    z * splitQuota z z (q z) + pruneLimit z z (q z)

theorem panelBudget_poly : Time.Poly panelBudget :=
  perQuery_poly.add (Form.Prices.Center.total_poly.add testCount_poly)

theorem attemptBudget_poly {q : ℕ → ℕ} (hq : Time.Poly q) : Time.Poly (attemptBudget q) :=
  (Time.Poly.id.mul (tailQuota_poly hq)).add (round_poly.mul panelBudget_poly)

theorem proposal_poly {q : ℕ → ℕ} (hq : Time.Poly q) : Time.Poly (proposalBudget q) :=
  ((siteBound_poly.add ((Time.Poly.id.add (.const 1)).mul (attemptBudget_poly hq))).add
    (Time.Poly.id.mul (splitQuota_poly hq))).add (prune_poly hq)

variable {n m t z : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
    {q : ℕ → ℕ}

namespace Proposal
open Site.Demand Form.Taylor
open scoped Classical

/-- One rank-solver family with the same argument n+t at all sites. -/
def ranks (S : FaceAlgorithm.Solvers q) (A : Refined T) : A.pool.Solvers (q (n+t)) :=
  fun i => S.rank (n+t) (A.site i).ne t 1
    ((site_edges i).trans (Nat.mul_le_mul (by omega) (by omega))) (by omega) (by omega)

def tails (S : FaceAlgorithm.Solvers q) (A : Refined T)
    (ht : 0 < t) (hl : 200*(tau t:ℝ) ≤ t) (i : Fin A.q) :=
  A.tailsAt i (ranks S A i) ht hl

def orientations (S : FaceAlgorithm.Solvers q) (A : Refined T) :=
  ∑ i, A.tailWork i (ranks S A i)

theorem orientation_bound (hq : Time.Poly q) (S : FaceAlgorithm.Solvers q) (A : Refined T)
    (ht : 0 < t) (hl : 200*(tau t:ℝ) ≤ t) (hz : n+t ≤ z) :
    orientations S A ≤ z * tailQuota z z (q z) := by
  refine le_trans (sum_le_sum fun i _ => A.tailWork_le i (ranks S A i) ht hl) ?_
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  exact Nat.mul_le_mul (A.size.trans (by omega))
    (tailQuota_mono (by omega) (by omega) (hq.mono hz))

/-- Inputs of the metric branch, with the integer exponents and the
actual list of paired demands. -/
structure MetricVisit (A : Refined T) (Q : Blocks A.pool) where
  data : Form.Prices.Data A.pool
  b : ℕ
  bits : b ≤ testBits (n+t)
  edges : List A.pool.Edge
  nodup : edges.Nodup
  classes : Batch A.pool Q 640000000
  powers : ∀ j, (classes.items j).I → ℤ
  pairs : Fin classes.count → Fin A.q → ℕ
  demands : ∀ j i, Site.Demand (A.site i) (pairs j i)

variable {A : Refined T} {Q : Blocks A.pool}

def metricWork (lp : Table.Solver) (M : MetricVisit A Q)
    (R : ∀ i, Site.Tails (A.site i) t) :=
  Form.Prices.Center.allCost M.data M.b M.edges M.classes M.powers +
  ∑ j : Fin M.classes.count, (Fintype.card A.BallJob +
    ∑ i, if M.pairs j i = 0 then 0 else
      (scanLP lp (M.demands j i) (R i) (order (A.site i))).1)

theorem metric_bound (lp : Table.Solver) (M : MetricVisit A Q)
    (R : ∀ i, Site.Tails (A.site i) t) (hz : n+t ≤ z) :
    metricWork lp M R ≤ Form.Prices.Center.totalBound z + testCount z :=
  Nat.add_le_add
    (Form.Prices.Center.all_bound M.data M.b M.nodup M.classes M.powers
      (by omega) (by omega) (M.bits.trans (testBits_poly.mono hz)) A.size)
    (jobs_le A M.classes (by omega) (by omega) lp M.pairs M.demands R)

/-- A query may be interrupted before the history has finished. -/
structure Visit (A : Refined T) where
  j : ℕ
  history : History A.pool
  issued : j < rounds A.pool
  valid : ValidHistory history j
  Q : Blocks A.pool
  basis : Q = asBlocks (panel A.pool history j)
  metric : Option (MetricVisit A Q)

def seriesWork (A : Refined T) :=
  let a := firstOrder n t (rounds A.pool)
  let r := Fintype.card (Fin n × Option A.pool.Edge)
  let c := Taylor.bits (Taylor.scale n t + (2*Fintype.card A.pool.Edge)^2) r a
  seriesCost r a c

theorem series_bound (V : Visit A) (hn : 0 < n) (hz : n+t ≤ z) : seriesWork A ≤ perQuery z := by
  obtain ⟨_,_,_,_,hc⟩ := evaluate_prefix A.pool hn (by omega : n ≤ z) (by omega)
    V.issued.le (L := fun i => (V.history i).real) (p := fun i => (V.history i).cost)
    (fun i hi => (V.valid i hi).1) (first_spec A.pool).2.1 (first_spec A.pool).2.2
  exact hc

def visitWork (lp : Table.Solver) (R : ∀ i, Site.Tails (A.site i) t) (V : Visit A) :=
  seriesWork A + match V.metric with
    | none => 0
    | some M => metricWork lp M R

theorem visit_bound (lp : Table.Solver) (R : ∀ i, Site.Tails (A.site i) t) (V : Visit A)
    (hn : 0 < n) (hz : n+t ≤ z) : visitWork lp R V ≤ panelBudget z := by
  apply Nat.add_le_add (series_bound V hn hz)
  cases V.metric with
  | none => exact Nat.zero_le _
  | some M => exact metric_bound lp M R hz

structure Attempt (T : Pack G x t) where
  state : Refined T
  visits : List (Visit state)

structure Split (T : Pack G x t) where
  state : Refined T
  prices : Prices state
  i : Fin state.q
  U : Finset (Fin ((state.site i).rank+1))
  W : Finset (Fin ((state.site i).rank+1))
  test : (state.site i).Test t (tau t) U W

structure Finish (T : Pack G x t) where
  state : Refined T
  prices : Prices state
  history : History state.pool
  valid : ValidHistory history (rounds state.pool)

variable (D : CostLP.IntegerCut.Solver) (S : FaceAlgorithm.Solvers q) (lp : Table.Solver)
    (hn : 0 < n) (ht : 0 < t) (hl : 200*(tau t:ℝ) ≤ t)

def attemptWork (a : Attempt T) :=
  orientations S a.state +
    (a.visits.map (visitWork lp (tails S a.state ht hl))).sum

theorem sum_map_le {α : Type*} {f : α → ℕ} (xs : List α) {r : ℕ}
    (h : ∀ y ∈ xs, f y ≤ r) : (xs.map f).sum ≤ xs.length*r := by
  have h' := List.sum_le_length_nsmul (xs.map f) r (by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact h y hy)
  rwa [List.length_map,smul_eq_mul] at h'

include hn in
theorem attempt_bound (hq : Time.Poly q) (hz : n+t ≤ z) (a : Attempt T)
    (ha : a.visits.length ≤ rounds a.state.pool) :
    attemptWork S lp ht hl a ≤ attemptBudget q z := by
  apply Nat.add_le_add (orientation_bound hq S a.state ht hl hz)
  refine le_trans (sum_map_le a.visits (fun V _ => visit_bound lp _ V hn hz)) ?_
  apply Nat.mul_le_mul_right
  refine ha.trans ((rounds_le _).trans ?_)
  unfold roundLimit inverseRate
  gcongr <;> omega

def splitWork (s : Split T) :=
  (s.prices.split D s.i (ranks S s.state s.i) s.test ht hl).work

theorem split_bound (hq : Time.Poly q) (hz : n+t ≤ z) (s : Split T) :
    splitWork D S ht hl s ≤ splitQuota z z (q z) :=
  (s.prices.split_cost D s.i (ranks S s.state s.i) s.test ht hl).trans
    (splitQuota_mono (by omega) (by omega) (hq.mono hz))

def pruneWork (f : Option (Finish T)) :=
  match f with
  | none => 0
  | some u => pruneCost u.state hn u.history u.prices (ranks S u.state)

include ht in
theorem finish_bound (hq : Time.Poly q) (hz : n+t ≤ z) (f : Option (Finish T)) :
    pruneWork S hn f ≤ pruneLimit z z (q z) := by
  cases f with
  | none => exact Nat.zero_le _
  | some u =>
    refine (pruneCost_le u.state hn ht u.history u.prices (ranks S u.state) u.valid).trans ?_
    have h := hq.mono hz
    simp only [pruneLimit,roundLimit,inverseRate]
    gcongr <;> omega

def work (T : Pack G x t) (attempts : List (Attempt T)) (splits : List (Split T))
    (finish : Option (Finish T)) :=
  siteWork D T hn ht + (attempts.map (attemptWork S lp ht hl)).sum +
    (splits.map (splitWork D S ht hl)).sum + pruneWork S hn finish

end Proposal

open Proposal

theorem proposal_bound (hq : Time.Poly q) (D : CostLP.IntegerCut.Solver)
    (S : FaceAlgorithm.Solvers q) (lp : Site.Demand.Table.Solver)
    (hn : 0 < n) (ht : 0 < t) (hl : 200*(tau t:ℝ) ≤ t)
    (T : Pack G x t) (attempts : List (Proposal.Attempt T)) (splits : List (Proposal.Split T))
    (finish : Option (Proposal.Finish T))
    (ha : attempts.length ≤ n+1) (hs : splits.length ≤ n)
    (hv : ∀ a ∈ attempts, a.visits.length ≤ rounds a.state.pool) :
    Proposal.work D S lp hn ht hl T attempts splits finish ≤ proposalBudget q (n+m+t) := by
  have hz : n+t ≤ n+m+t := by omega
  have hi := (initial_cost D T hn ht).2.2.2.2.2.1
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hi ?_) ?_)
    (finish_bound S hn ht hq hz finish)
  · refine (sum_map_le attempts (fun a h => attempt_bound S lp hn ht hl hq hz a (hv a h))).trans ?_
    exact Nat.mul_le_mul_right _ (by omega)
  refine (sum_map_le splits (fun s _ => split_bound D S ht hl hq hz s)).trans ?_
  exact Nat.mul_le_mul_right _ (by omega)

/-- A controller keeping counters instead of storing visit histories
may charge one full final extraction and all starts, splits and panels. -/
def proposalQuota (q : ℕ → ℕ) (n m t starts splits panels : ℕ) :=
  siteBound (n+m+t) +
    (starts * (n * tailQuota n t (q (n+t))) + panels * panelBudget (n+t)) +
    splits * splitQuota n t (q (n+t)) + pruneLimit n t (q (n+t))

theorem proposal_quota_le (hq : Time.Poly q) {a s u : ℕ}
    (ha : a ≤ n+1) (hs : s ≤ n) (hu : u ≤ a * roundLimit n t) :
    proposalQuota q n m t a s u ≤ proposalBudget q (n+m+t) := by
  have hz : n+t ≤ n+m+t := by omega
  have hn : n ≤ n+m+t := by omega
  have ht : t ≤ n+m+t := by omega
  have hq' := hq.mono hz
  have ha' := ha.trans (Nat.succ_le_succ hn)
  have hr : roundLimit n t ≤ roundLimit (n+m+t) (n+m+t) := by
    unfold roundLimit inverseRate
    gcongr
  have hu' := hu.trans (Nat.mul_le_mul ha' hr)
  unfold proposalQuota proposalBudget attemptBudget
  rw [Nat.mul_add (n+m+t+1), ← Nat.mul_assoc (n+m+t+1) (roundLimit _ _)]
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl
    (Nat.add_le_add (Nat.mul_le_mul ha' (Nat.mul_le_mul hn (tailQuota_mono hn ht hq')))
      (Nat.mul_le_mul hu' (panelBudget_poly.mono hz))))
    (Nat.mul_le_mul (hs.trans hn) (splitQuota_mono hn ht hq'))) ?_
  simp only [pruneLimit]
  gcongr

theorem Execution.proposal_quota {C : ℝ} {A B : Refined T} {s u : ℕ}
    (run : Execution C A B s u) (hq : Time.Poly q) :
    proposalQuota q n m t (s+1) s u ≤ proposalBudget q (n+m+t) := by
  have hs : s ≤ n := (run.bounds (by omega : n ≤ n+t) (by omega)).1.trans (Nat.sub_le _ _)
  exact proposal_quota_le hq (Nat.succ_le_succ hs) hs run.count.2.2

end ThinTrees.Refined
