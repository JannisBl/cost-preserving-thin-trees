module

public import ThinTrees.CheckedResponse
public import ThinTrees.ProposalBudget

@[expose] public section

/-! # One attempt, including the final query on every exit path -/

noncomputable section
namespace ThinTrees.Refined.Proposal
open Form Form.Prices.Center Finset
open scoped Classical
variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
    {A : Refined T} {j : ℕ}

def metricLog (R : Panel A.pool) (hb : panelSize R ≤ testBits (n+t))
    (h : Gate t) (hn : 0 < n) (hQ : Test (asBlocks R))
    (ht : Triangle (totalTest (asBlocks R)) (Form.eps T)) : MetricVisit A (asBlocks R) :=
  let hd := Form.Prices.metric hQ hn h.pos ht
  let F := menuAt R h hn hQ ht
  { data := dataQ R
    b := panelSize R
    bits := hb
    edges := univ.toList
    nodup := nodup_toList _
    classes := F
    powers := fun c => fun i : ↥(kept (dataQ R) (panelSize R) h.pos c) => i.val.1
    pairs := fun c i => (((classes (represents R) h.pos hn hd hQ (allEdges A.pool)).items c).geom.selection.S i).card
    demands := demand A (represents R) h.pos hn hd hQ (allEdges A.pool) }

variable (lp : Site.Demand.Table.Solver) (h : Gate t) (tail : ∀ i, Site.Tails (A.site i) t)
    (hn : 0 < n)

def visit (H : History A.pool) (hj : j < rounds A.pool) (hv : ValidHistory H j) : Visit A :=
  let R := panel A.pool H j
  let hb := panelSize_le R (panel_bits_of_height (panelHeight A hn hj.le hv))
  ⟨j,H,hj,hv,asBlocks R,rfl,match he : violation R with
    | some _ => none
    | none => some (metricLog R hb h hn (panel_test hn hj.le hv) (passed R he))⟩

abbrev Outcome (A : Refined T) (j : ℕ) :=
  Option (Fault A ⊕ {H : History A.pool // ValidHistory H j})

def advance (H : History A.pool) (hj : j < rounds A.pool) (hv : ValidHistory H j) :
    Outcome A (j+1) :=
  match answer (panel A.pool H j) lp h tail hn (panel_test hn hj.le hv) with
  | none => none
  | some (.inl w) => some (.inl w)
  | some (.inr r) => some (.inr ⟨Function.update H j r.val,
      hv.extend hn hj r.property.1 r.property.2⟩)

theorem advance_ok (H : History A.pool) (hj : j < rounds A.pool)
    (hv : ValidHistory H j) (hf : Favorable t) :
    advance lp h tail hn H hj hv ≠ none := by
  unfold advance
  split
  · rename_i he
    exact (answer_ok _ _ _ _ _ _ hf he).elim
  all_goals simp

/-- Reverse chronological order avoids copying a prefix at each step. -/
structure Trial (A : Refined T) (j : ℕ) where
  log : List (Visit A)
  length : log.length ≤ j
  result : Outcome A j
  success : Favorable t → result ≠ none

def trial : (j : ℕ) → j ≤ rounds A.pool → Trial A j
  | 0, _ => ⟨[],le_rfl,some (.inr ⟨fun _ => ⟨0,0⟩,fun i hi => by omega⟩),by simp⟩
  | j+1, hj => by
    let u := trial j (by omega)
    match he : u.result with
    | none => exact ⟨u.log,u.length.trans j.le_succ,none,fun hf => (u.success hf he).elim⟩
    | some (.inl w) => exact ⟨u.log,u.length.trans j.le_succ,some (.inl w),by simp⟩
    | some (.inr H) => exact ⟨visit h hn H.val hj H.property :: u.log,
        Nat.succ_le_succ u.length,advance lp h tail hn H.val hj H.property,
        advance_ok lp h tail hn H.val hj H.property⟩

/-- Only the integer clock is used by the program. -/
def loop : Trial A (rounds A.pool) :=
  (time_eq A.pool) ▸ trial lp h tail hn (ticks n t (Fintype.card A.pool.Edge)) (time_eq A.pool).le

end ThinTrees.Refined.Proposal
