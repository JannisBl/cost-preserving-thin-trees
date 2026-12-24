module

public import ThinTrees.CheckedProposal
public import ThinTrees.DemandTimeSolver
public import ThinTrees.ExpandedWork

@[expose] public section

/-! # Work on the guarded proposal path

The trace records a prefix of queries in every attempt. Reserve the
whole class schedule for a visited metric query, even when a split
terminates its scan early. Each deletion test is charged for the sparse
input, a basic answer, and the conditional-expectation calculations.
-/

noncomputable section
namespace ThinTrees.Refined.Proposal
open FaceAlgorithm Form
variable {n m t z : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
    {q : ℕ → ℕ} {A : Refined T}

abbrev Visit.input (v : Visit A) := panel A.pool v.history v.j

def Visit.menu (v : Visit A) : Option (Menu v.input) :=
  v.metric.map fun M => cast (congrArg (fun Q => Batch A.pool Q 640000000) v.basis) M.classes

def Visit.calculation (v : Visit A) :=
  Response.cost v.input (testBits (n+t)) v.menu

def responseBound (z : ℕ) := Response.budget (z+testBits z)

theorem response_poly : Time.Poly responseBound := Response.poly.comp (.add .id testBits_poly)

variable (D : CostLP.IntegerCut.Solver) (S : Solvers q) (lp : Site.Demand.Table.BasicSolver)
    (hn : 0 < n) (h : Gate t)

structure SizedVisit (v : Visit A) (S : Solvers q) (lp : Site.Demand.Table.BasicSolver)
    (h : Gate t) : Prop where
  response : Response.Evaluated v.input (testBits (n+t))
  charge : v.calculation ≤ responseBound (n+t)
  deletion : ∀ M, v.metric = some M → ∀ c i,
    A.DeletionSizes i (M.demands c i) (tails S A h.pos h.large i) lp (n+t)

include hn in
theorem sized_visit (v : Visit A) : SizedVisit v S lp h := by
  have hb := panel_bits_of_height (panelHeight A hn v.issued.le v.valid)
  exact ⟨Response.evaluated hb,Response.limit hb v.menu A.size (by omega) (by omega) (by omega),
    fun _ _ _ _ => deletion_sizes _ _ _ _ _ le_rfl⟩

/-- In addition to the recorded comparisons and queries, reserve the
index scans for the two pure shores and the integer order search. -/
def allowancePerVisit (z : ℕ) :=
  testCount z * (deletionBudget z + (z+2)^4) + (degree z + 1)^2

theorem allowance_poly : Time.Poly allowancePerVisit :=
  .add (.mul testCount_poly (deletionBudget_poly.add ((Time.Poly.id.add (.const 2)).pow 4)))
    ((degree_poly.add (.const 1)).pow 2)

def extraAttempt (a : Attempt T) :=
  (a.visits.map Visit.calculation).sum + a.visits.length * allowancePerVisit (n+t)

def attemptLimit (z : ℕ) := roundLimit z z * (responseBound z + allowancePerVisit z)

theorem limit_poly : Time.Poly attemptLimit := round_poly.mul (response_poly.add allowance_poly)

include hn in
theorem extra_le (a : Attempt T) (ha : a.visits.length ≤ rounds a.state.pool) :
    extraAttempt a ≤ attemptLimit (n+t) := by
  have hv (v : Visit a.state) : v.calculation ≤ responseBound (n+t) := by
    have hb := panel_bits_of_height (panelHeight a.state hn v.issued.le v.valid)
    exact Response.limit hb v.menu a.state.size (by omega) (by omega) (by omega)
  have hh : a.visits.length ≤ roundLimit (n+t) (n+t) := by
    refine ha.trans ((rounds_le _).trans ?_)
    unfold roundLimit inverseRate
    gcongr <;> omega
  rw [attemptLimit,Nat.mul_add]
  exact Nat.add_le_add ((sum_map_le a.visits (fun v _ => hv v)).trans
    (Nat.mul_le_mul_right _ hh)) (Nat.mul_le_mul_right _ hh)

def Plan.charge (u : Plan T n) :=
  work D S lp.toSolver hn h.pos h.large T u.attempts u.splits u.finish +
    (u.attempts.map extraAttempt).sum

def planBound (q : ℕ → ℕ) (z : ℕ) := proposalBudget q z + (z+1) * attemptLimit z

theorem plan_poly (hq : Time.Poly q) : Time.Poly (planBound q) :=
  .add (proposal_poly hq) (.mul (.add .id (.const 1)) limit_poly)

theorem Plan.charge_le (u : Plan T n) (hq : Time.Poly q) :
    u.charge D S lp hn h ≤ planBound q (n+m+t) := by
  refine Nat.add_le_add (proposal_bound hq D S lp.toSolver hn h.pos h.large T
    u.attempts u.splits u.finish u.starts u.changes u.short) ?_
  exact (sum_map_le u.attempts (fun a ha => extra_le hn a (u.short a ha))).trans
    (Nat.mul_le_mul (u.starts.trans (by omega)) (limit_poly.mono (by omega)))

def guardCost (t : ℕ) := 2*(t+1)+6

def cost (G : Graph (n+1) m) : ProposalCost G :=
  fun _ _ t T => guardCost t +
    if he : gate t = true then
      let g := (gate_iff _).mp he
      if hn : 0 < n then (start D S lp.toSolver hn g T).charge D S lp hn g else 0
    else 0

def bound (q : ℕ → ℕ) (z : ℕ) := guardCost z + planBound q z

theorem poly (hq : Time.Poly q) : Time.Poly (bound q) :=
  .add (.add (.mul (.const 2) (.add .id (.const 1))) (.const 6)) (plan_poly hq)

theorem bounded (G : Graph (n+1) m) (hq : Time.Poly q) :
    (cost D S lp G).Bounded (bound q) := by
  intro z hz t T _ _
  refine Nat.add_le_add (show guardCost t ≤ guardCost (n+m+t) by unfold guardCost; omega) ?_
  split
  · dsimp only
    split
    · exact Plan.charge_le _ _ _ _ _ _ hq
    exact Nat.zero_le _
  exact Nat.zero_le _

end ThinTrees.Refined.Proposal
