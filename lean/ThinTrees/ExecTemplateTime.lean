module

public import ThinTrees.ExecTemplateExpr

@[expose] public section

/-! # Polynomial time for arithmetic on the generated expressions -/

namespace ThinTrees.ExecTemplate
open ThinTrees.Runtime Runtime.Halving RuntimeThreshold Marginal
open Midpoint Midpoint.Program RuntimeEntropy.ChartOrder
open RuntimeEllipsoid (vector)
open Turing.MultiTapeTM ComputableInPolyTime

variable {X : Type} {enc : X ↪ List Bool}
  {x : X → Form} {i j k l a b w : X → ℕ} {c : X → Bool} {q : X → ℚ}
  {f t : X → Expr} {y : X → Template}

theorem ids_time (hx : ComputableInPolyTime x enc encForm) :
    ComputableInPolyTime (fun z => ids (x z)) enc (encList encUnary) :=
  Augmentation.edges_time.comp hx.fst'.fst'

theorem count_time (hx : ComputableInPolyTime x enc encForm) :
    ComputableInPolyTime (fun z => count (x z)) enc encUnary :=
  (ids_time hx).length_list'

theorem grids_time (hx : ComputableInPolyTime x enc encForm) :
    ComputableInPolyTime (fun z => grids (x z)) enc encUnary :=
  hx.snd'.snd'.fst'.length_list'

theorem bins_time (hx : ComputableInPolyTime x enc encForm) :
    ComputableInPolyTime (fun z => bins (x z)) enc encUnary :=
  hx.snd'.snd'.snd'.fst'.length_list'

theorem eps_time (hx : ComputableInPolyTime x enc encForm) :
    ComputableInPolyTime (fun z => eps (x z)) enc encRat :=
  hx.snd'.snd'.snd'.snd'.fst'

theorem coeff_time (hx : ComputableInPolyTime x enc encForm) :
    ComputableInPolyTime (fun z => coeff (x z)) enc encRat :=
  hx.snd'.snd'.snd'.snd'.snd'

theorem path_time (hx : ComputableInPolyTime x enc encForm) :
    ComputableInPolyTime (fun z => path (x z)) enc encEdges :=
  hx.snd'.fst'

theorem prize_time (hx : ComputableInPolyTime x enc encForm)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun z => prize (x z) (i z)) enc encRat :=
  listGetDWithInput hx.fst'.snd' hi 0

theorem scale_time (hx : ComputableInPolyTime x enc encForm)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun z => scale (x z) (j z)) enc encRat :=
  (listGetDWithInput hx.snd'.snd'.snd'.fst' hj (0,0)).snd'

theorem value_time (hx : ComputableInPolyTime x enc encForm)
    (ha : ComputableInPolyTime a enc encUnary) :
    ComputableInPolyTime (fun z => value (x z) (a z)) enc encRat :=
  (listGetDWithInput hx.snd'.snd'.fst' ha ((0,0),0)).snd'

theorem label_time (hx : ComputableInPolyTime x enc encForm)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun z => label (x z) (i z)) enc encUnary :=
  listGetDWithInput (ids_time hx) hi 0

theorem idx_time (hx : ComputableInPolyTime x enc encForm)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun z => idx (x z) (k z)) enc encUnary :=
  idxOfWithInput (ids_time hx) hk

theorem owner_time (hx : ComputableInPolyTime x enc encForm)
    (ha : ComputableInPolyTime a enc encUnary) :
    ComputableInPolyTime (fun z => owner (x z) (a z)) enc encUnary :=
  idx_time hx (listGetDWithInput hx.snd'.snd'.fst' ha ((0,0),0)).fst'.fst'

theorem width_time (hx : ComputableInPolyTime x enc encForm) :
    ComputableInPolyTime (fun z => width (x z)) enc encUnary :=
  unary_mul' (count_time hx) (const 2)

theorem dim_time (hx : ComputableInPolyTime x enc encForm) :
    ComputableInPolyTime (fun z => dim (x z)) enc encUnary :=
  unary_mul' (width_time hx) (width_time hx)

theorem gridPos_time (hx : ComputableInPolyTime x enc encForm)
    (ha : ComputableInPolyTime a enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun z => gridPos (x z) (a z) (i z)) enc encUnary :=
  unary_add' (dim_time hx) (unary_add' (count_time hx)
    (unary_add' hi (unary_mul' (unary_add' (const 2) (unary_add' (dim_time hx) (count_time hx))) ha)))

theorem binPos_time (hx : ComputableInPolyTime x enc encForm)
    (hl : ComputableInPolyTime l enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun z => binPos (x z) (l z) (i z)) enc encUnary :=
  RuntimeEntropy.pos_time (count_time hx) (grids_time hx) hl hi

theorem native_time (hx : ComputableInPolyTime x enc encForm)
    (hi : ComputableInPolyTime i enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun z => native (x z) (i z) (j z)) enc encUnary :=
  unary_add' hj (unary_mul' (width_time hx) hi)

theorem sub_time (hx : ComputableInPolyTime x enc encForm)
    (ha : ComputableInPolyTime a enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun z => sub (x z) (a z) (i z) (j z)) enc encUnary :=
  gridPos_time hx ha (unary_add' (const 2) (native_time hx hi hj))

theorem ker_time (hx : ComputableInPolyTime x enc encForm)
    (hl : ComputableInPolyTime l enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun z => ker (x z) (l z) (i z) (j z)) enc encUnary :=
  binPos_time hx hl (native_time hx hi hj)

theorem lit_time (hq : ComputableInPolyTime q enc encRat) :
    ComputableInPolyTime (fun z => lit (q z)) enc encExpr :=
  cons' (hq.prod (const [])) (const [])

theorem atVar_time (hc : ComputableInPolyTime c enc encBool)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun z => atVar (c z) (i z)) enc encExpr :=
  cons' ((const 1).prod (cons' ((const false).prod (hc.prod hi)) (const []))) (const [])

theorem times_time (hf : ComputableInPolyTime f enc encExpr)
    (ht : ComputableInPolyTime t enc encExpr) :
    ComputableInPolyTime (fun z => times (f z) (t z)) enc encExpr :=
  by
  have hp := fst encTerm encTerm
  have hq := snd encTerm encTerm
  have hm := (rat_mul' hp.fst' hq.fst').prod (listAppend' hp.snd' hq.snd')
  unfold times
  apply flatMapWithInput hf
  exact mapWith hm (snd enc encTerm) (ht.comp (fst enc encTerm))

theorem minus_time (hf : ComputableInPolyTime f enc encExpr)
    (ht : ComputableInPolyTime t enc encExpr) :
    ComputableInPolyTime (fun z => minus (f z) (t z)) enc encExpr :=
  listAppend' hf (times_time (const (lit (-1))) ht)


theorem endpoint_time {u : X → PrizeWalk.Token} (hx : ComputableInPolyTime x enc encForm)
    (hu : ComputableInPolyTime u enc PrizeWalk.encToken) :
    ComputableInPolyTime (fun z => endpoint (x z) (u z)) enc encUnary :=
  hu.snd'.ite (unary_add' (count_time hx) (idx_time hx hu.fst')) (idx_time hx hu.fst')

end ThinTrees.ExecTemplate
