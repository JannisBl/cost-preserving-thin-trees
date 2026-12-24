module

public import ThinTrees.ExecTaylor

@[expose] public section

/-! # Multitape time of the rational Taylor recurrence -/

namespace ThinTrees.Runtime.Series
open Turing.MultiTapeTM ComputableInPolyTime
open Deletion.Metric (Table encTable read_time)
open DenseLP.Binary (encVec)

theorem identity_time : ComputableInPolyTime identity encUnary encTable := by
  unfold identity
  apply listTabulate id'
  apply listTabulate (fst _ _)
  exact ite_decide ((fst _ encUnary).snd'.decide_eq' (snd _ encUnary)) (const 1) (const 0)

abbrev encStep := encProd encRequest encState

theorem next_time : ComputableInPolyTime (fun p : Request × State => next p.1.1 p.1.2.2 p.2)
    encStep encTable := by
  have x := fst encRequest encState
  have y := snd encRequest encState
  have u := fst encStep encUnary
  have i := snd encStep encUnary
  have v := fst (encProd encStep encUnary) encUnary
  have j := snd (encProd encStep encUnary) encUnary
  have z := fst (encProd (encProd encStep encUnary) encUnary) encUnary
  have k := snd (encProd (encProd encStep encUnary) encUnary) encUnary
  have b := u.comp v
  have c := b.comp z
  unfold next
  apply listTabulate x.fst'
  apply listTabulate (x.fst'.comp u)
  refine rat_div' (rat_sum.comp ?_) (rat_natCast.comp (unary_to_binary.comp
    (unary_succ.comp (y.fst'.comp b))))
  apply listTabulate (x.fst'.comp b)
  exact rat_mul' (read_time (y.snd'.comp c) ((i.comp v).comp z) k)
    (read_time (x.snd'.snd'.comp c) k (j.comp z))

theorem capacity_time {X : Type} {enc : X ↪ List Bool} {n b : X → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => capacity (n x) (b x)) enc encUnary := by
  have h := unary_add' (unary_mul' (const 3) hb) (const 6)
  have hr := unary_mul' hn (unary_add' (unary_mul' (const 2) h) (const 1))
  exact unary_mul' hn (unary_add' (unary_mul' (const 2) hr) (const 1))

theorem step_time : ComputableInPolyTime (fun p : Request × State => step p.1 p.2)
    encStep encState := by
  have h := fst encRequest encState
  have hc := capacity_time h.fst' h.snd'.fst'
  have ha := ite_decide (unary_le' ((encoding_length encTable).comp next_time) hc)
    next_time (const [])
  exact (unary_succ.comp (snd encRequest encState).fst').prod ha

variable {X : Type} {enc : X ↪ List Bool} {x : X → Request} {a : X → ℕ}

theorem evaluate_time (hx : ComputableInPolyTime x enc encRequest)
    (ha : ComputableInPolyTime a enc encUnary) :
    ComputableInPolyTime (fun i => evaluate (x i) (a i)) enc encTable := by
  have h := id' (encIn := encRequest)
  have hc := unary_add' (capacity_time h.fst' h.snd'.fst') (const 2)
  have hi := (const 0 (encOut := encUnary) (encIn := enc)).prod (identity_time.comp hx.fst')
  refine (iterateWith_of_bounded_growth (step := step) hx ha hi step_time
    (hc.comp hx).polyBounded ?_).snd'
  intro i s
  simp only [step,length_encProd,encUnary_apply,List.length_replicate,Function.comp_apply]
  split
  · omega
  · simp only [encTable,length_encList,List.map_nil,List.sum_nil]
    omega

theorem sum_time (hx : ComputableInPolyTime x enc encRequest)
    (ha : ComputableInPolyTime a enc encUnary) :
    ComputableInPolyTime (fun i => sum (x i) (a i)) enc encTable := by
  have u := fst enc encUnary
  have i := snd enc encUnary
  have v := fst (encProd enc encUnary) encUnary
  have j := snd (encProd enc encUnary) encUnary
  have b := u.comp v
  have l := listTabulate (g := fun i k => evaluate (x i) k) ha (evaluate_time (hx.comp u) i)
  have z := fst (encProd (encProd enc encUnary) encUnary) encTable
  unfold sum
  apply listTabulate hx.fst'
  apply listTabulate (hx.fst'.comp u)
  apply rat_sum.comp
  exact mapWith (read_time (snd _ encTable) ((i.comp v).comp z) (j.comp z)) id' (l.comp b)

end ThinTrees.Runtime.Series
