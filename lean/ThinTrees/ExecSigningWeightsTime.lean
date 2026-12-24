module

public import ThinTrees.ExecSigningWeights

@[expose] public section

/-! # Binary running time for the frame weight loop -/

namespace ThinTrees.ExecSigning
open ThinTrees.Runtime RuntimeDet DenseLP.Binary
open Turing.MultiTapeTM ComputableInPolyTime

variable (P : DenseLP.Machine) {X : Type} {enc : X ↪ List Bool}
  {q : X → List ℚ} {e b m : X → ℕ} {g : X → GraphData}

theorem scale_time : ComputableInPolyTime scale encUnary encRat := by
  have hb := rat_natCast.comp unary_to_binary
  unfold scale
  simp only [sq]
  exact rat_div' (const 1) (rat_mul' (const 4) (rat_mul' hb hb))

theorem change_time (hb : ComputableInPolyTime b enc encUnary)
    (hq : ComputableInPolyTime q enc encVec) (he : ComputableInPolyTime e enc encUnary) :
    ComputableInPolyTime (fun x => change (b x) (q x) (e x)) enc encVec := by
  have hx := fst enc encUnary
  have hi := snd enc encUnary
  have hv := listGetDWithInput (hq.comp hx) hi 0
  unfold change
  apply listTabulate hq.length_list'
  exact ite_decide (hi.decide_eq' (he.comp hx))
    (rat_mul' (rat_sub' (const 1) (scale_time.comp (hb.comp hx))) hv) hv

theorem det_time (hg : ComputableInPolyTime g enc encGraphData)
    (hq : ComputableInPolyTime q enc encVec) :
    ComputableInPolyTime (fun x => det P (g x) (q x)) enc encRat :=
  (determinant_time P).comp (lap_time (dim_time.comp hg) hg hq)

theorem test_time : ComputableInPolyTime (fun p : (Problem × List ℚ) × ℕ =>
    test P p.1.1 p.1.2 p.2) (encProd encStage encUnary) encBool := by
  have hx := fst encStage encUnary
  have hb := hx.fst'.snd'
  have hd := rat_natCast.comp (unary_to_binary.comp hb)
  have hg := hx.fst'.fst'
  have hq := hx.snd'
  have hv := change_time hb hq (snd encStage encUnary)
  exact rat_lt' (det_time P hg hv) (rat_mul' (det_time P hg hq)
    (rat_sub' (const 1) (rat_mul' (scale_time.comp hb)
      (rat_div' (rat_add' (const 1) (rat_div' (const 1) hd)) hd))))

theorem raw_time : ComputableInPolyTime (fun p : Problem × List ℚ => raw P p.1 p.2)
    encStage encVec := by
  have hq := snd encProblem encVec
  have hl := filterWithInput (test := fun (x : Problem × List ℚ) => test P x.1 x.2)
    (range.comp hq.length_list') (test_time P)
  exact ((listIsEmpty' encUnary).comp hl).ite hq
    (change_time (fst encProblem encVec).snd' hq (listHeadDWithInput hl (const 0)))

theorem fuel_time (hm : ComputableInPolyTime m enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => Frame.fuel (m x) (b x)) enc encUnary :=
  unary_mul' (unary_mul' (const 8) ((unary_pow 4).comp hb)) hm

theorem cap_time (hm : ComputableInPolyTime m enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => cap (m x) (b x)) enc encUnary := by
  have hf := unary_add' (unary_add' (unary_add' (const 4) hb) hb) (const 1)
  have hw := unary_mul' (fuel_time hm hb) hf
  exact unary_mul' hm (unary_add' (unary_mul' (const 2)
    (unary_add' (unary_mul' (const 3) hw) (const 7))) (const 1))

theorem update_time : ComputableInPolyTime (fun p : Problem × List ℚ => update P p.1 p.2)
    encStage encVec := by
  have hx := fst encProblem encVec
  exact ite_decide (unary_le' ((encoding_length encVec).comp (raw_time P))
    (cap_time hx.fst'.snd'.length_list' hx.snd')) (raw_time P) (snd _ _)

theorem weights_time : ComputableInPolyTime (weights P) encProblem encVec := by
  have hm := (fst encGraphData encUnary).snd'.length_list'
  have hb := snd encGraphData encUnary
  refine iterateWith_of_bounded_growth (step := update P) id' (fuel_time hm hb)
    (replicate hm (const 1)) (update_time P) (cap_time hm hb).polyBounded ?_
  intro x s
  simp only [update]
  split <;> omega

end ThinTrees.ExecSigning
