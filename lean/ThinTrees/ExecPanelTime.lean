module

public import ThinTrees.ExecPanel

@[expose] public section

/-! # Multitape computation of a trial panel -/

namespace ThinTrees.Runtime.Series
open Turing.MultiTapeTM ComputableInPolyTime
open Deletion.Metric (Table table encTable read_time)

theorem shift_time : ComputableInPolyTime (fun p : Input × ℕ => shift p.1 p.2)
    (encProd encInput encUnary) encTable := by
  have x := fst encInput encUnary
  have s := snd encInput encUnary
  have n := x.fst'.fst'
  have t := x.fst'.snd'.fst'
  have hN := rat_natCast.comp (unary_to_binary.comp (ticks_time n t x.fst'.snd'.snd'))
  have hρ := rat_div' (const 1) (rat_natCast.comp (unary_to_binary.comp (rate_time n t)))
  have hc := rat_div' hρ (const 4)
  have hf := rat_neg.comp (rat_div' hc (budget_time n t))
  have u := fst (encProd encInput encUnary) encUnary
  have i := snd (encProd encInput encUnary) encUnary
  have v := fst (encProd (encProd encInput encUnary) encUnary) encUnary
  have j := snd (encProd (encProd encInput encUnary) encUnary) encUnary
  have b := u.comp v
  have z := fst (encProd (encProd (encProd encInput encUnary) encUnary) encUnary) encFamily
  have q := listGetDWithInput (snd _ encFamily) ((s.comp b).comp z) []
  unfold shift
  apply listTabulate n
  apply listTabulate (n.comp u)
  have ha := read_time q ((i.comp v).comp z) (j.comp z)
  have hl := rat_sum.comp (mapWith ha id' (x.snd'.comp b))
  have hd := ite_decide ((i.comp v).decide_eq' j)
    (const 1 (encOut := encRat)) (const 0)
  exact rat_add' (rat_mul' (hf.comp b) hl) (rat_mul' ((rat_mul' hc hN).comp b) hd)

theorem sums_time : ComputableInPolyTime sums encInput encFamily := by
  have x := fst encSettings encPast
  have n := x.fst'
  have t := x.snd'.fst'
  have e := x.snd'.snd'
  have hb := Refined.testBits_poly.unary.comp (unary_add' n t)
  have ha := order_time n t (ticks_time n t e)
  have y := fst encInput encUnary
  unfold sums
  apply listTabulate (unary_succ.comp e)
  exact sum_time ((n.comp y).prod ((hb.comp y).prod shift_time)) (ha.comp y)

theorem trace_time : ComputableInPolyTime trace encTable encRat := by
  have hi := snd encTable encUnary
  unfold trace
  apply rat_sum.comp
  apply listTabulate (length_list' id')
  exact read_time (fst encTable encUnary) hi hi

theorem divide_time : ComputableInPolyTime (fun p : ℚ × Table => divide p.1 p.2)
    (encProd encRat encTable) encTable := by
  unfold divide
  apply mapWithInput (snd encRat encTable)
  apply mapWithInput (snd _ DenseLP.Binary.encVec)
  exact rat_div' (snd _ encRat) (fst _ encRat).fst'.fst'

theorem panels_time : ComputableInPolyTime panels encInput encFamily := by
  have hr := rat_sum.comp (trace_time.map.comp sums_time)
  exact mapWith divide_time hr sums_time

end ThinTrees.Runtime.Series
