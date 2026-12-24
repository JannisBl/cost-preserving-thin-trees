module

public import ThinTrees.ExecTemplateTime

@[expose] public section

/-! # Time for chart projections and local expressions -/

namespace ThinTrees.ExecTemplate
open ThinTrees.Runtime Runtime.Halving RuntimeThreshold Marginal
open Midpoint Midpoint.Program RuntimeEntropy.ChartOrder
open RuntimeEllipsoid (vector)
open Turing.MultiTapeTM ComputableInPolyTime

variable {X : Type} {enc : X ↪ List Bool}
  {x : X → Form} {i j k l a b w : X → ℕ} {c : X → Bool} {q : X → ℚ}
  {f t : X → Expr} {y : X → Template}

theorem project_time {k : X → ℕ → ℕ → ℕ} (r : ℚ)
    (hi : ComputableInPolyTime i enc encUnary) (hj : ComputableInPolyTime j enc encUnary)
    (hij : ComputableInPolyTime (fun z => k z (i z) (j z)) enc encUnary)
    (hji : ComputableInPolyTime (fun z => k z (j z) (i z)) enc encUnary) :
    ComputableInPolyTime (fun z => project (k z) r (i z) (j z)) enc encExpr :=
  ite_decide (hi.decide_eq' hj) (const (lit r))
    (times_time (listAppend' (atVar_time (const false) hij) (atVar_time (const false) hji))
      (const (lit (2⁻¹))))

theorem N_time (hx : ComputableInPolyTime x enc encForm)
    (hi : ComputableInPolyTime i enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun z => N (x z) (i z) (j z)) enc encExpr :=
  project_time (k := fun z => native (x z)) 0 hi hj (native_time hx hi hj) (native_time hx hj hi)

theorem B_time (hx : ComputableInPolyTime x enc encForm)
    (ha : ComputableInPolyTime a enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun z => B (x z) (a z) (i z) (j z)) enc encExpr :=
  project_time (k := fun z => sub (x z) (a z)) 0 hi hj (sub_time hx ha hi hj) (sub_time hx ha hj hi)

theorem K_time (hx : ComputableInPolyTime x enc encForm)
    (hl : ComputableInPolyTime l enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun z => K (x z) (l z) (i z) (j z)) enc encExpr :=
  project_time (k := fun z => ker (x z) (l z)) 1 hi hj (ker_time hx hl hi hj) (ker_time hx hl hj hi)

theorem s_time (hx : ComputableInPolyTime x enc encForm)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun z => s (x z) (i z)) enc encExpr :=
  atVar_time (const false) (unary_add' (dim_time hx) hi)

theorem u_time (hx : ComputableInPolyTime x enc encForm)
    (hc : ComputableInPolyTime c enc encBool)
    (ha : ComputableInPolyTime a enc encUnary) :
    ComputableInPolyTime (fun z => u (x z) (c z) (a z)) enc encExpr :=
  atVar_time hc (gridPos_time hx ha (const 0))

theorem v_time (hx : ComputableInPolyTime x enc encForm)
    (ha : ComputableInPolyTime a enc encUnary) :
    ComputableInPolyTime (fun z => v (x z) (a z)) enc encExpr :=
  atVar_time (const false) (gridPos_time hx ha (const 1))

theorem rv_time (hx : ComputableInPolyTime x enc encForm)
    (hc : ComputableInPolyTime c enc encBool)
    (ha : ComputableInPolyTime a enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun z => rv (x z) (c z) (a z) (i z)) enc encExpr :=
  atVar_time hc (gridPos_time hx ha (unary_add' (const 2) (unary_add' (dim_time hx) hi)))

theorem zv_time (hx : ComputableInPolyTime x enc encForm)
    (hl : ComputableInPolyTime l enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun z => zv (x z) (l z) (i z)) enc encExpr :=
  atVar_time (const false) (binPos_time hx hl (unary_add' (dim_time hx) hi))

theorem fixed_time (hf : ComputableInPolyTime f enc encExpr) :
    ComputableInPolyTime (fun z => fixed (f z)) enc encTemplate :=
  ((const false).prod (hf.prod (const ([],[])))).prod (const [])

theorem A_time (hx : ComputableInPolyTime x enc encForm) :
    ComputableInPolyTime (fun z => A (x z)) enc encRat :=
  rat_div' (const 4) (rat_pow' (eps_time hx) (const 2))

theorem Z_time (hx : ComputableInPolyTime x enc encForm)
    (ha : ComputableInPolyTime a enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun z => Z (x z) (a z) (i z) (j z)) enc encExpr :=
  minus_time (N_time hx hi hj) (B_time hx ha hi hj)

theorem gap_time (hx : ComputableInPolyTime x enc encForm)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun z => gap (x z) (i z)) enc encExpr :=
  N_time hx hi (unary_add' (count_time hx) hi)

theorem dist_time (hx : ComputableInPolyTime x enc encForm)
    (ha : ComputableInPolyTime a enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun z => dist (x z) (a z) (i z)) enc encExpr :=
  B_time hx ha hi (unary_add' (count_time hx) hi)

theorem cross_time (hx : ComputableInPolyTime x enc encForm)
    (hl : ComputableInPolyTime l enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun z => cross (x z) (l z) (i z)) enc encExpr :=
  K_time hx hl hi (unary_add' (count_time hx) hi)

theorem psi_time (hx : ComputableInPolyTime x enc encForm)
    (ha : ComputableInPolyTime a enc encUnary) :
    ComputableInPolyTime (fun z => psi (x z) (a z)) enc encExpr :=
  listAppend' (times_time (lit_time (value_time hx ha)) (v_time hx ha)) (dist_time hx ha (owner_time hx ha))

theorem sq_time (hf : ComputableInPolyTime f enc encExpr)
    (ht : ComputableInPolyTime t enc encExpr) :
    ComputableInPolyTime (fun z => sq (f z) (t z)) enc encExpr :=
  minus_time (times_time (times_time (const (lit 2)) hf) ht) (times_time hf hf)

theorem besselPiece_time (hx : ComputableInPolyTime x enc encForm)
    (ha : ComputableInPolyTime a enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun z => besselPiece (x z) (a z) (i z)) enc encPiece :=
  (label_time hx hi).prod ((times_time (const (lit (-(2:ℚ)⁻¹)))
    (sq_time (rv_time hx (const true) ha hi) (rv_time hx (const false) ha hi))).prod
      (const ([],[])))

theorem besselExpr_time (hx : ComputableInPolyTime x enc encForm)
    (ha : ComputableInPolyTime a enc encUnary) :
    ComputableInPolyTime (fun z => besselExpr (x z) (a z)) enc encExpr :=
  minus_time (minus_time (times_time (lit_time (rat_mul' (const 2) (A_time hx))) (v_time hx ha))
    (sq_time (u_time hx (const true) ha) (u_time hx (const false) ha)))
    (const (times [] (lit (2⁻¹))))


end ThinTrees.ExecTemplate
