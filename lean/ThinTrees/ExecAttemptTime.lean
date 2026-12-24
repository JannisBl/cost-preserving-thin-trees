module

public import ThinTrees.ExecAttemptStep
public import ThinTrees.ExecOracleModel

@[expose] public section

/-! # Polynomial control of all adaptive Taylor rounds

The inputs to the two separation branches have a uniform length
bound. Append one reply per round. The resulting estimate holds even
on inputs that fail to encode any graph or valid history. -/

namespace ThinTrees.Runtime.Attempt
open Turing.MultiTapeTM ComputableInPolyTime
open ExecSites (Trial encTrial)
open Deletion.Visit (encOut)
open Series (Family encFamily)

theorem view_le (x : Trial) (r : Rows) :
    (encFamily (view x r)).length ≤ cap x := by
  unfold view
  dsimp only
  split
  · assumption
  exact Nat.zero_le _

theorem extend_le (s : State) (y : Reply) :
    (encState (y.1,s.2 ++ [y.2])).length ≤ (encState s).length + 2*(encReply y).length + 1 := by
  simp only [encState,encReply,encRows,length_encProd,encList_append,List.length_append]
  have h : (encList encEntry [y.2]).length = 2 * (encEntry y.2).length + 1 := by simp
  rw [h]
  simp only [encEntry,length_encProd]
  omega

theorem loop_time (B : DenseLP.Machine) :
    ComputableInPolyTime (loop B) encTrial encState := by
  have hr := (respond_time B).comp attach_time
  obtain ⟨p,hp,hb⟩ := ExecOracle.majorant hr.polyBounded_length
  have hl := unary_add' (unary_succ.comp (unary_mul' (const 2) (encoding_length encTrial))) cap_time
  have hu := unary_succ.comp (unary_mul' (const 2) (hp.unary.comp hl))
  refine iterateWith_of_bounded_growth (step := step B) id' rounds_time (const ([],[]))
    (step_time B) hu.polyBounded ?_
  intro x s
  let v := view x s.2
  have hc : (encProd encTrial encFamily (x,v)).length ≤ 2*(encTrial x).length+1+cap x := by
    rw [length_encProd]
    exact Nat.add_le_add_left (view_le x s.2) _
  have h : (encReply (respond B (attach x v))).length ≤ p (2*(encTrial x).length+1+cap x) :=
    (hb (x,v)).trans (hp.mono hc)
  change (encState (step B x s)).length ≤ (encState s).length +
    (2 * p (2*(encTrial x).length + 1 + cap x) + 1)
  rw [step]
  split
  · have hh := extend_le s (respond B (attach x v))
    exact hh.trans (by rw [← Nat.add_assoc]; gcongr)
  exact Nat.le_add_right _ _

end ThinTrees.Runtime.Attempt
