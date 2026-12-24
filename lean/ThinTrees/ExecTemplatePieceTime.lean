module

public import ThinTrees.ExecTemplateProjectTime

@[expose] public section

/-! # Time for the signed, free and objective contributions -/

namespace ThinTrees.ExecTemplate
open ThinTrees.Runtime Runtime.Halving RuntimeThreshold Marginal
open Midpoint Midpoint.Program RuntimeEntropy.ChartOrder
open RuntimeEllipsoid (vector)
open Turing.MultiTapeTM ComputableInPolyTime

variable {X : Type} {enc : X ↪ List Bool}
  {x : X → Form} {i j k l a b w : X → ℕ} {c : X → Bool} {q : X → ℚ}
  {f t : X → Expr} {y : X → Template}


theorem rvar_time (r c : Bool) (q : ℚ) (hx : ComputableInPolyTime x enc encForm)
    (ha : ComputableInPolyTime a enc encUnary) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun z => rvar (x z) r (a z) (i z) c q) enc encExpr := by
  cases c
  · exact times_time (const (lit q)) (u_time hx (const r) ha)
  exact rv_time hx (const r) ha hi

theorem ownExpr_time (c : Bool) (q : ℚ)
    (hx : ComputableInPolyTime x enc encForm)
    (ha : ComputableInPolyTime a enc encUnary) :
    ComputableInPolyTime (fun z => ownExpr (x z) (a z) c q) enc encExpr := by
  have hi := owner_time hx ha
  exact minus_time (times_time (lit_time (value_time hx ha)) (rvar_time false c q hx ha hi))
    (minus_time (times_time (const (lit 2)) (s_time hx hi)) (gap_time hx hi))

theorem tangentExpr_time (c : Bool) (q : ℚ)
    (hx : ComputableInPolyTime x enc encForm)
    (ha : ComputableInPolyTime a enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun z => tangentExpr (x z) (a z) (b z) (i z) c q) enc encExpr := by
  have hw (z : Bool) := minus_time (rvar_time z c q hx ha hi) (rvar_time z c q hx hb hi)
  have hu := owner_time hx ha
  have hv := owner_time hx hb
  have hr := value_time hx hb
  have hf := listAppend' (times_time (lit_time hr) (v_time hx ha)) (dist_time hx ha hv)
  have hm := rat_div' hr (rat_mul' (const 2) (A_time hx))
  exact ite_decide (hu.decide_ne hv) (minus_time (minus_time hf (psi_time hx hb))
    (times_time (lit_time hm) (sq_time (hw true) (hw false)))) (const (lit 0))

theorem scoreExpr_time (c : Bool) (q : ℚ)
    (hx : ComputableInPolyTime x enc encForm)
    (hl : ComputableInPolyTime l enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun z => scoreExpr (x z) (l z) (i z) c q) enc encExpr := by
  have he := eps_time hx
  have hs := scale_time hx hl
  have hk := rat_le' (rat_mul' hs (prize_time hx hi)) he
  have hw := rat_sub' (const 2) (rat_div' he (const 2))
  have hz : ComputableInPolyTime (fun z => if c then zv (x z) (l z) (i z)
      else times (lit q) (minus (lit 1) (cross (x z) (l z) (i z)))) enc encExpr := by
    cases c
    · exact times_time (const (lit q)) (minus_time (const (lit 1)) (cross_time hx hl hi))
    exact zv_time hx hl hi
  exact ite_decide hk (minus_time hz (times_time (lit_time hs)
    (minus_time (times_time (lit_time hw) (s_time hx hi)) (gap_time hx hi)))) (const (lit 0))


theorem dynamicRow_time {r : X → Bool → ℚ → Expr} (hx : ComputableInPolyTime x enc encForm)
    (hi : ComputableInPolyTime i enc encUnary)
    (hr : ∀ c q, ComputableInPolyTime (fun z => r z c q) enc encExpr) :
    ComputableInPolyTime (fun z => dynamicRow (x z) (i z) (r z)) enc encTemplate :=
  (const (false,[],[],[])).prod (cons' ((label_time hx hi).prod
    ((hr true (-1)).prod ((hr false 1).prod (hr false (-1))))) (const []))

theorem targetExpr_time (hx : ComputableInPolyTime x enc encForm) :
    ComputableInPolyTime (fun z => targetExpr (x z)) enc encExpr := by
  have ht := range.comp (count_time hx)
  have hf := hx.comp (fst enc encUnary)
  have hg := flatMapWithInput (f := fun z => gap (x z)) ht (gap_time hf (snd _ _))
  have hs := flatMapWithInput (f := fun z => s (x z)) ht (s_time hf (snd _ _))
  have hp := hx.comp (fst enc PrizePath.encPair)
  have hk := snd enc PrizePath.encPair
  have hl := flatMapWithInput (f := fun z ij =>
    N (x z) (endpoint (x z) ij.1) (endpoint (x z) ij.2)) (path_time hx)
    (N_time hp (endpoint_time hp hk.fst') (endpoint_time hp hk.snd'))
  exact minus_time (minus_time (minus_time hs
    (times_time (lit_time (rat_add' (const (1/2)) (eps_time hx))) hg))
    (times_time (lit_time (coeff_time hx)) hl)) (const (variableAt (true,false,0)))

end ThinTrees.ExecTemplate
