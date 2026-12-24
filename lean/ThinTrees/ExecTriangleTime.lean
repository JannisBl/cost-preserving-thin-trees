module

public import ThinTrees.ExecTriangle

@[expose] public section

/-! # Multitape implementation of the triangle and metric branches -/

namespace ThinTrees.Runtime.TriangleScan
open Turing.MultiTapeTM ComputableInPolyTime
open Centers (Query Answer encQuery encAnswer)
open Deletion.Metric (Table encTable diagonal_time total_time coord_time epsilon_time)

theorem bad_time : ComputableInPolyTime (fun p => bad p.1 p.2)
    (encProd encQuery encId) encBool := by
  have h := (fst encQuery encId).fst'.fst'.fst'
  have A := total_time.comp h
  have a := (snd encQuery encId).fst'
  have b := (snd encQuery encId).snd'.fst'
  have c := (snd encQuery encId).snd'.snd'
  have e := epsilon_time h.fst' h.snd'.fst'
  exact rat_lt' (rat_add' (rat_add' (diagonal_time h.fst' A a b)
    (diagonal_time h.fst' A b c)) e) (diagonal_time h.fst' A a c)

theorem failures_time : ComputableInPolyTime failures encQuery (encList encId) := by
  have hn := (id' (encIn := encQuery)).fst'.fst'.fst'.fst'
  have hv := unary_range' (unary_succ.comp hn)
  exact filterWithInput (test := bad) (LeafLP.product_time hv (LeafLP.product_time hv hv)) bad_time

variable {X : Type} {enc : X ↪ List Bool} {n t : X → ℕ} {v : X → Id}

theorem factor_time (hn : ComputableInPolyTime n enc encUnary)
    (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun x => factor (n x) (t x)) enc encRat := by
  have hg := rat_natCast.comp (unary_to_binary.comp ((Deletion.up_time 1 12).comp ht))
  have hm := rat_natCast.comp (unary_to_binary.comp (unary_mul' ht hn))
  exact rat_div' (rat_add' (rat_mul' (rat_mul' (const 2) hg) hm) (const 1)) (epsilon_time hn ht)

theorem triangle_time (hn : ComputableInPolyTime n enc encUnary)
    (ht : ComputableInPolyTime t enc encUnary) (hv : ComputableInPolyTime v enc encId) :
    ComputableInPolyTime (fun x => triangle (n x) (t x) (v x)) enc encTable := by
  have u := fst enc encUnary
  have i := snd enc encUnary
  have w := fst (encProd enc encUnary) encUnary
  have j := snd (encProd enc encUnary) encUnary
  have q := u.comp w
  have hp {f g : X → ℕ} (a : ComputableInPolyTime f enc encUnary)
      (b : ComputableInPolyTime g enc encUnary) :=
    rat_mul' (coord_time (a.comp q) (b.comp q) (i.comp w)) (coord_time (a.comp q) (b.comp q) j)
  have a := hv.fst'
  have b := hv.snd'.fst'
  have c := hv.snd'.snd'
  unfold triangle
  apply listTabulate hn
  apply listTabulate (hn.comp u)
  exact rat_mul' ((factor_time hn ht).comp q) (rat_sub' (rat_sub' (hp a c) (hp a b)) (hp c b))

theorem answer_time (B : DenseLP.Machine) :
    ComputableInPolyTime (answer B) encQuery encAnswer := by
  have h := (id' (encIn := encQuery)).fst'.fst'.fst'
  have hv := listGetDWithInput failures_time (const 0) (0,0,0)
  exact ite_decide (failures_time.length_list'.decide_eq' (const 0)) (Centers.metric_time B)
    ((const []).prod (triangle_time h.fst' h.snd'.fst' hv))

end ThinTrees.Runtime.TriangleScan
