module

public import ThinTrees.ExecSitesSize
public import ThinTrees.ExecSitesExpand
public import ThinTrees.ExecSitesPrune
public import ThinTrees.ExecOracleModel

@[expose] public section

/-! # Polynomially many restarts before a single pruning pass

One iteration either computes a strict refinement or stores the complete
report. Subsequent iterations leave a stored report unchanged. Only the
current list of quotients is passed to a new attempt. A guard on this list
bounds state growth even if a malformed input produces invalid quotients. -/

namespace ThinTrees.Runtime.ExecSites
open Turing.MultiTapeTM ComputableInPolyTime
open Marginal CostLP.IntegerCut.EK
abbrev encEvent := encProd encBool (encProd encUnary (encProd Deletion.encIds Deletion.encIds))

abbrev State := Bool × List Cell × Report
abbrev encState := encProd encBool (encProd encFamily encReport)
abbrev encStart := encProd encInput encFamily

def fresh (l : List Cell) : State := (false,l,default)

def trial (p : Input) (l : List Cell) : Trial := (p.1,p.2.length,l,p.2)

variable (U : UniformProgram) (run : Trial → Report)

def update (x : Trial) (r : Report) : State :=
  let c := r.1.headD default
  if c.1 then fresh (changeAt U x c.2.1 c.2.2.1 c.2.2.2) else (true,x.2.2.1,r)

def process (p : Input) (l : List Cell) : State :=
  let x := trial p l
  update U x (run x)

def tick (p : Input) (s : State) : State :=
  if s.1 || decide (limit p < (encFamily s.2.1).length) then s
  else process U run p s.2.1

def scan (p : Input) :=
  (tick U run p)^[vertices p.1] (fresh (initial U p))

def finish (p : Input) (s : State) : Option Signed :=
  if s.1 && s.2.2.1.isEmpty then prune (trial p s.2.1,s.2.2) else none

def generate (p : Input) : Option Signed :=
  if Refined.gate p.2.length then finish p (scan U run p) else none

theorem fresh_time : ComputableInPolyTime fresh encFamily encState :=
  (const false).prod (id'.prod (const default))

theorem trial_time :
    ComputableInPolyTime (fun p => trial p.1 p.2) encStart encTrial := by
  have h := fst encInput encFamily
  exact h.fst'.prod (h.snd'.length_list'.prod ((snd _ _).prod h.snd'))

theorem update_time :
    ComputableInPolyTime (fun p => update U p.1 p.2) encDone encState := by
  have h := id' (encIn := encDone)
  have x := h.fst'
  have r := h.snd'
  have c := (headD default (encA := encEvent)).comp r.fst'
  have hc := (changeAt_time U).comp (x.prod c.snd')
  exact c.fst'.ite (fresh_time.comp hc) ((const true).prod (x.snd'.snd'.fst'.prod r))

theorem finish_time : ComputableInPolyTime (fun x => finish x.1 x.2)
    (encProd encInput encState) (encSilentOption encSigned) := by
  have p := fst encInput encState
  have s := snd encInput encState
  have h := bool_and' s.fst' ((listIsEmpty (encA := encEvent)).comp s.snd'.snd'.fst')
  have x := trial_time.comp (p.prod s.snd'.fst')
  exact h.ite (prune_time.comp (x.prod s.snd'.snd')) (const none)

variable {run}

theorem process_time (hr : ComputableInPolyTime run encTrial encReport) :
    ComputableInPolyTime (fun p => process U run p.1 p.2) encStart encState :=
  (update_time U).comp (trial_time.prod (hr.comp trial_time))

theorem tick_time (hr : ComputableInPolyTime run encTrial encReport) :
    ComputableInPolyTime (fun p => tick U run p.1 p.2) (encProd encInput encState) encState := by
  have p := fst encInput encState
  have s := snd encInput encState
  have h := unary_lt' (limit_time.comp p) ((encoding_length encFamily).comp s.snd'.fst')
  exact (bool_or' s.fst' h).ite s ((process_time U hr).comp (p.prod s.snd'.fst'))

theorem scan_time (hr : ComputableInPolyTime run encTrial encReport) :
    ComputableInPolyTime (scan U run) encInput encState := by
  obtain ⟨q,hq,h⟩ := ExecOracle.majorant (process_time U hr).polyBounded_length
  let b (p : Input) := 2*(encInput p).length + 1 + limit p
  have hb : PolyBounded (fun p => (encInput p).length) b :=
    (((PolyBounded.const 2).mul .self).add (.const 1)).add limit_time.polyBounded
  have hg := PolyBounded.comp (g := b) (size' := id) (v := q)
    ⟨q,hq.bounded,fun _ => le_rfl⟩ hb
  have hn := vertices_time.comp (fst encPoint Face.encTrees)
  refine iterateWith_of_bounded_growth (step := tick U run) id' hn
    (fresh_time.comp (initial_time U)) (tick_time U hr) hg ?_
  intro p s
  change (encState (tick U run p s)).length ≤ (encState s).length + q (b p)
  unfold tick
  split
  · exact Nat.le_add_right _ _
  rename_i hh
  have hl : (encFamily s.2.1).length ≤ limit p := by simpa using (not_or.mp
    (show ¬ (s.1 = true ∨ decide (limit p < (encFamily s.2.1).length) = true) by
      simpa only [Bool.or_eq_true] using hh)).2
  have he : (encStart (p,s.2.1)).length ≤ b p := by
    rw [encStart,length_encProd]
    exact Nat.add_le_add_left hl _
  exact ((h (p,s.2.1)).trans (hq.mono he)).trans (Nat.le_add_left _ _)

theorem generate_time (hr : ComputableInPolyTime run encTrial encReport) :
    ComputableInPolyTime (generate U run) encInput (encSilentOption encSigned) := by
  have ht := (snd encPoint Face.encTrees).length_list'
  exact (Deletion.Guard.gate_time.comp ht).ite
    (finish_time.comp (id'.prod (scan_time U hr))) (const none)

end ThinTrees.Runtime.ExecSites
