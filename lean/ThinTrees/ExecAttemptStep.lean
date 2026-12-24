module

public import ThinTrees.ExecAttemptData
public import ThinTrees.ExecAttemptRows
public import ThinTrees.CheckedResponse

@[expose] public section

/-! # A single step of the guarded auxiliary-form construction

A capped panel is the only information about the previous replies
read by the separation routine. Its bound depends on the trial input,
including the number of records, and holds on every valid prefix. -/

namespace ThinTrees.Runtime.Attempt
open Turing.MultiTapeTM ComputableInPolyTime Refined Marginal
open ExecSites (Trial encTrial)
open Deletion.Visit (Out encOut stopped)
open Series (Family encFamily)
open Centers (Query encQuery)

abbrev Reply := Out × Entry
abbrev encReply := encProd encOut encEntry
abbrev State := Out × Rows
abbrev encState := encProd encOut encRows
abbrev encJob := encProd encTrial encRows

def cap (x : Trial) :=
  (count x + 1) * (2 * Series.capacity (dim x) (testBits (dim x + x.2.1)) + 1)

def view (x : Trial) (r : Rows) : Family :=
  let p := Series.panels ((dim x,x.2.1,count x),r.map Prod.fst)
  if (encFamily p).length ≤ cap x then p else []

def respond (B : DenseLP.Machine) (q : Query) : Reply :=
  let y := TriangleScan.answer B q
  let r := Centers.row q.1.1 y.2
  if y.1.length = 0 then
    if r.2.2 then ([],r.2.1,r.1) else (stopped,[],[])
  else (y.1,[],[])

def step (B : DenseLP.Machine) (x : Trial) (s : State) : State :=
  if s.1.length = 0 then
    let y := respond B (attach x (view x s.2))
    (y.1,s.2 ++ [y.2])
  else s

def loop (B : DenseLP.Machine) (x : Trial) := (step B x)^[rounds x] ([],[])

theorem cap_time : ComputableInPolyTime cap encTrial encUnary := by
  have t := (id' (encIn := encTrial)).snd'.fst'
  have h := Series.capacity_time dim_time (testBits_poly.unary.comp (unary_add' dim_time t))
  exact unary_mul' (unary_succ.comp count_time) (unary_add' (unary_mul' (const 2) h) (const 1))

theorem view_time : ComputableInPolyTime (fun p => view p.1 p.2) encJob encFamily := by
  have x := fst encTrial encRows
  have hs := (dim_time.comp x).prod (x.snd'.fst'.prod (count_time.comp x))
  have hh := (id' (encIn := encEntry)).fst'.map.comp (snd encTrial encRows)
  have hp := Series.panels_time.comp (hs.prod hh)
  exact ite_decide (unary_le' ((encoding_length encFamily).comp hp) (cap_time.comp x)) hp (const [])

theorem respond_time (B : DenseLP.Machine) : ComputableInPolyTime (respond B) encQuery encReply := by
  have y := TriangleScan.answer_time B
  have z := (id' (encIn := encQuery)).fst'.fst'
  have r := Centers.row_time.comp (z.prod y.snd')
  exact ite_decide (y.fst'.length_list'.decide_eq' (const 0))
    (r.snd'.snd'.ite ((const []).prod (r.snd'.fst'.prod r.fst')) (const (stopped,[],[])))
    (y.fst'.prod (const ([],[])))

theorem step_time (B : DenseLP.Machine) :
    ComputableInPolyTime (fun p => step B p.1 p.2) (encProd encTrial encState) encState := by
  have x := fst encTrial encState
  have s := snd encTrial encState
  have p := view_time.comp (x.prod s.snd')
  have y := (respond_time B).comp (attach_time.comp (x.prod p))
  exact ite_decide (s.fst'.length_list'.decide_eq' (const 0))
    (y.fst'.prod (listAppend' s.snd' (cons' y.snd' (const [])))) s

variable {n m t : ℕ} {G : Graph (n+1) m} {z : QVector m} {T : Pack G (real z) t}
  (A : Refined T) (v : Refined.Prices A) (hz : real z ∈ G.poly)

include hz in
theorem view_eq (hn : 0 < n) {j : ℕ} {H : History A.pool}
    (hj : j ≤ Refined.rounds A.pool) (h : ValidHistory H j) :
    view (input A v) (rows (ExecSites.order A.pool) H j) =
      Series.pack (ExecSites.order A.pool) (panel A.pool H j) := by
  let L := ExecSites.order A.pool
  let R := panel A.pool H j
  have hb := panel_bits_of_height (panelHeight A hn hj h)
  have hl : (encFamily (Series.pack L R)).length ≤ cap (input A v) := by
    rw [cap,dim_eq A v hz,count_eq]
    refine length_encList_le_mul Deletion.Metric.encTable ?_ ?_
    · rw [Series.pack,List.length_map,Series.length]
    intro a ha
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp ha
    exact Series.table_bound (R e) (hb e)
  rw [view,dim_eq A v hz,count_eq,rows_blocks]
  change (if (encFamily (Series.panels (Series.input L H j))).length ≤ cap (input A v)
    then Series.panels (Series.input L H j) else []) = _
  rw [Series.panels_eq L hj h,ite_eq_left hl]

end ThinTrees.Runtime.Attempt
