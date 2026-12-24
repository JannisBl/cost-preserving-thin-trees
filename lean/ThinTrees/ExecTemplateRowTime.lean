module

public import ThinTrees.ExecTemplatePieceTime

@[expose] public section

/-! # Uniform time for each kind of threshold inequality -/

namespace ThinTrees.ExecTemplate
open ThinTrees.Runtime Runtime.Halving RuntimeThreshold Marginal
open Midpoint Midpoint.Program RuntimeEntropy.ChartOrder
open RuntimeEllipsoid (vector)
open Turing.MultiTapeTM ComputableInPolyTime

variable {X : Type} {enc : X ↪ List Bool}
  {x : X → Form} {i j k l a b w : X → ℕ} {c : X → Bool} {q : X → ℚ}
  {f t : X → Expr} {y : X → Template}

theorem makeNn_time (hx : ComputableInPolyTime x enc encForm)
    (hi : ComputableInPolyTime i enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun z => makeNn (x z) (i z) (j z)) enc encTemplate :=
  fixed_time (N_time hx hi hj)

theorem makeTri_time (hx : ComputableInPolyTime x enc encForm)
    (hi : ComputableInPolyTime i enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun z => makeTri (x z) (i z) (j z) (k z)) enc encTemplate :=
  fixed_time (minus_time (listAppend' (N_time hx hi hj) (N_time hx hj hk)) (N_time hx hi hk))

theorem makeDiameter_time (hx : ComputableInPolyTime x enc encForm)
    (hi : ComputableInPolyTime i enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun z => makeDiameter (x z) (i z) (j z)) enc encTemplate :=
  fixed_time (minus_time (const (lit 2)) (N_time hx hi hj))

theorem makeLower_time (hx : ComputableInPolyTime x enc encForm)
    (hw : ComputableInPolyTime w enc encUnary) :
    ComputableInPolyTime (fun z => makeLower (x z) (w z)) enc encTemplate :=
  fixed_time (s_time hx hw)

theorem makePrize_time (hx : ComputableInPolyTime x enc encForm)
    (hw : ComputableInPolyTime w enc encUnary) :
    ComputableInPolyTime (fun z => makePrize (x z) (w z)) enc encTemplate :=
  fixed_time (minus_time (lit_time (prize_time hx hw)) (s_time hx hw))

theorem makeEdge_time (hx : ComputableInPolyTime x enc encForm)
    (hw : ComputableInPolyTime w enc encUnary) :
    ComputableInPolyTime (fun z => makeEdge (x z) (w z)) enc encTemplate :=
  fixed_time (minus_time (gap_time hx hw) (s_time hx hw))

theorem makeSubN_time (hx : ComputableInPolyTime x enc encForm)
    (ha : ComputableInPolyTime a enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun z => makeSubN (x z) (a z) (i z) (j z)) enc encTemplate :=
  fixed_time (B_time hx ha hi hj)

theorem makeSubT_time (hx : ComputableInPolyTime x enc encForm)
    (ha : ComputableInPolyTime a enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun z => makeSubT (x z) (a z) (i z) (j z) (k z)) enc encTemplate :=
  fixed_time (minus_time (listAppend' (B_time hx ha hi hj) (B_time hx ha hj hk))
    (B_time hx ha hi hk))

theorem makeResN_time (hx : ComputableInPolyTime x enc encForm)
    (ha : ComputableInPolyTime a enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun z => makeResN (x z) (a z) (i z) (j z)) enc encTemplate :=
  fixed_time (Z_time hx ha hi hj)

theorem makeResT_time (hx : ComputableInPolyTime x enc encForm)
    (ha : ComputableInPolyTime a enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun z => makeResT (x z) (a z) (i z) (j z) (k z)) enc encTemplate :=
  fixed_time (minus_time (listAppend' (Z_time hx ha hi hj) (Z_time hx ha hj hk))
    (Z_time hx ha hi hk))

theorem makeULo_time (hx : ComputableInPolyTime x enc encForm)
    (ha : ComputableInPolyTime a enc encUnary) :
    ComputableInPolyTime (fun z => makeULo (x z) (a z)) enc encTemplate :=
  fixed_time (u_time hx (const false) ha)

theorem makeUHi_time (hx : ComputableInPolyTime x enc encForm)
    (ha : ComputableInPolyTime a enc encUnary) :
    ComputableInPolyTime (fun z => makeUHi (x z) (a z)) enc encTemplate :=
  fixed_time (minus_time (lit_time (A_time hx)) (u_time hx (const false) ha))

theorem makeCLo_time (hx : ComputableInPolyTime x enc encForm)
    (ha : ComputableInPolyTime a enc encUnary) :
    ComputableInPolyTime (fun z => makeCLo (x z) (a z)) enc encTemplate :=
  fixed_time (v_time hx ha)

theorem makeCHi_time (hx : ComputableInPolyTime x enc encForm)
    (ha : ComputableInPolyTime a enc encUnary) :
    ComputableInPolyTime (fun z => makeCHi (x z) (a z)) enc encTemplate :=
  fixed_time (minus_time (lit_time (A_time hx)) (v_time hx ha))

theorem makeQc_time (hx : ComputableInPolyTime x enc encForm)
    (ha : ComputableInPolyTime a enc encUnary) :
    ComputableInPolyTime (fun z => makeQc (x z) (a z)) enc encTemplate :=
  fixed_time (minus_time (times_time (gap_time hx (owner_time hx ha)) (const (lit (2⁻¹))))
    (times_time (lit_time (value_time hx ha)) (v_time hx ha)))

theorem makePsi_time (hx : ComputableInPolyTime x enc encForm)
    (ha : ComputableInPolyTime a enc encUnary) :
    ComputableInPolyTime (fun z => makePsi (x z) (a z)) enc encTemplate :=
  fixed_time (minus_time (gap_time hx (owner_time hx ha)) (psi_time hx ha))

theorem makeOwn_time (hx : ComputableInPolyTime x enc encForm)
    (ha : ComputableInPolyTime a enc encUnary) :
    ComputableInPolyTime (fun z => makeOwn (x z) (a z)) enc encTemplate :=
  dynamicRow_time (r := fun z => ownExpr (x z) (a z)) hx (owner_time hx ha)
    (fun c q => ownExpr_time c q hx ha)

theorem makeBessel_time (hx : ComputableInPolyTime x enc encForm)
    (ha : ComputableInPolyTime a enc encUnary) :
    ComputableInPolyTime (fun z => makeBessel (x z) (a z)) enc encTemplate := by
  have hp := fst enc encUnary
  have hb := mapWithInput (f := fun z => besselPiece (x z) (a z)) (range.comp (count_time hx))
    (besselPiece_time (hx.comp hp) (ha.comp hp) (snd enc encUnary))
  exact ((const false).prod ((besselExpr_time hx ha).prod (const ([],[])))).prod hb

theorem makeTangent_time (hx : ComputableInPolyTime x enc encForm)
    (ha : ComputableInPolyTime a enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary)
    (hw : ComputableInPolyTime w enc encUnary) :
    ComputableInPolyTime (fun z => makeTangent (x z) (a z) (b z) (w z)) enc encTemplate :=
  dynamicRow_time (r := fun z => tangentExpr (x z) (a z) (b z) (w z)) hx hw
    (fun c q => tangentExpr_time c q hx ha hb hw)

theorem makePsd_time (hx : ComputableInPolyTime x enc encForm)
    (hl : ComputableInPolyTime l enc encUnary) :
    ComputableInPolyTime (fun z => makePsd (x z) (l z)) enc encTemplate :=
  ((const true).prod ((const []).prod
    (RuntimeEntropy.layout_time (count_time hx) (grids_time hx) hl))).prod (const [])

theorem makeKernel_time (hx : ComputableInPolyTime x enc encForm)
    (hl : ComputableInPolyTime l enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun z => makeKernel (x z) (l z) (i z) (j z)) enc encTemplate :=
  fixed_time (ite_decide (hi.decide_ne hj)
    (minus_time (times_time (lit_time (scale_time hx hl)) (N_time hx hi hj))
      (minus_time (const (lit 1)) (K_time hx hl hi hj))) (const (lit 0)))

theorem makeScore_time (hx : ComputableInPolyTime x enc encForm)
    (hl : ComputableInPolyTime l enc encUnary)
    (hw : ComputableInPolyTime w enc encUnary) :
    ComputableInPolyTime (fun z => makeScore (x z) (l z) (w z)) enc encTemplate :=
  dynamicRow_time (r := fun z => scoreExpr (x z) (l z) (w z)) hx hw
    (fun c q => scoreExpr_time c q hx hl hw)

theorem makeTarget_time (hx : ComputableInPolyTime x enc encForm) :
    ComputableInPolyTime (fun z => makeTarget (x z)) enc encTemplate :=
  fixed_time (targetExpr_time hx)

end ThinTrees.ExecTemplate
