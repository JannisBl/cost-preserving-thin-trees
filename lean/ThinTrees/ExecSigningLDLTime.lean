module

public import ThinTrees.ExecSigningLDL

@[expose] public section

/-! # Binary cost of all principal solves and radical factors -/

namespace ThinTrees.ExecSigning
open ThinTrees.Runtime RuntimeDet DenseLP.Binary
open Runtime.Deletion.Metric (read_time)
open Turing.MultiTapeTM ComputableInPolyTime
open Discrepancy.SigningData (encPair encRow)

variable (P : DenseLP.Machine) {X : Type} {enc : X ↪ List Bool} {g : X → GraphData}
  {a : X → Mat} {v : X → List ℚ} {i e : X → ℕ} {w : X → ℚ}

theorem line_time (ha : ComputableInPolyTime a enc encMat)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => line P (a x) (i x)) enc encVec := by
  have hx := fst enc encUnary
  have hy := fst (encProd enc encUnary) encUnary
  have hj := snd enc encUnary
  have hm : ComputableInPolyTime (fun x => leading (a x) (i x)) enc encMat := by
    unfold leading
    apply listTabulate hi
    apply listTabulate (hi.comp hx)
    exact read_time (ha.comp hy.fst') hy.snd' (snd _ _)
  have hr : ComputableInPolyTime (fun x => rhs (a x) (i x)) enc encVec := by
    unfold rhs
    apply listTabulate hi
    exact read_time (ha.comp hx) hj (hi.comp hx)
  have hv := linear_time P hm hr
  unfold line
  apply listTabulate ha.length_list'
  exact rat_sub' (ite_decide (hj.decide_eq' (hi.comp hx)) (const 1) (const 0))
    (ite_decide (unary_lt' hj (hi.comp hx)) (listGetDWithInput (hv.comp hx) hj 0) (const 0))

theorem quadratic_time (ha : ComputableInPolyTime a enc encMat)
    (hv : ComputableInPolyTime v enc encVec) :
    ComputableInPolyTime (fun x => quadratic (a x) (v x)) enc encRat := by
  have hx := fst enc encUnary
  have hy := fst (encProd enc encUnary) encUnary
  have hj := snd (encProd enc encUnary) encUnary
  unfold quadratic
  apply rat_sum.comp
  apply listTabulate ha.length_list'
  apply rat_mul' (listGetDWithInput (hv.comp hx) (snd _ _) 0)
  apply rat_sum.comp
  apply listTabulate (ha.length_list'.comp hx)
  exact rat_mul' (read_time (ha.comp hy.fst') hy.snd' hj)
    (listGetDWithInput (hv.comp hy.fst') hj 0)

theorem inner_time (hv : ComputableInPolyTime v enc encVec)
    (hg : ComputableInPolyTime g enc encGraphData) (he : ComputableInPolyTime e enc encUnary) :
    ComputableInPolyTime (fun x => inner (v x) (g x) (e x)) enc encRat := by
  have hx := fst enc encUnary
  have hj := snd enc encUnary
  unfold inner
  apply rat_sum.comp
  apply listTabulate hv.length_list'
  exact rat_mul' (listGetDWithInput (hv.comp hx) hj 0)
    (edge_time (hg.comp hx) (he.comp hx) hj)

theorem coord_time (hg : ComputableInPolyTime g enc encGraphData)
    (ha : ComputableInPolyTime a enc encMat) (hw : ComputableInPolyTime w enc encRat)
    (he : ComputableInPolyTime e enc encUnary) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => coord P (g x) (a x) (w x) (e x) (i x)) enc encPair := by
  have hv := line_time P ha hi
  exact (inner_time hv hg he).prod (rat_div' (rat_div' hw (quadratic_time ha hv)) (const 2))

theorem block_time (hg : ComputableInPolyTime g enc encGraphData)
    (ha : ComputableInPolyTime a enc encMat) (hw : ComputableInPolyTime w enc encRat)
    (he : ComputableInPolyTime e enc encUnary) :
    ComputableInPolyTime (fun x => block P (g x) (a x) (w x) (e x)) enc encRow := by
  have hx := fst enc encUnary
  unfold block
  apply listTabulate ha.length_list'
  exact coord_time P (hg.comp hx) (ha.comp hx) (hw.comp hx) (he.comp hx) (snd _ _)

end ThinTrees.ExecSigning
