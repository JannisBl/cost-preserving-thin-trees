module

public import ThinTrees.RuntimeDeletionBalls

@[expose] public section

/-! # Uniform running time of a class visit -/

namespace ThinTrees.Runtime.Deletion.Visit
open Turing.MultiTapeTM ComputableInPolyTime
open DenseLP (Machine)
open DenseLP.Binary (encVec)
open LeafLP (product_time)

theorem jobs_time : ComputableInPolyTime jobs encBatch (encList encJob) := by
  have hx := id' (encIn := encBatch)
  have hv := range.comp hx.fst'.length_list'
  exact product_time hv (product_time hv
    (product_time (range.comp hx.snd'.length_list') (const [false,true])))

theorem pure_time {X : Type} {enc : X ↪ List Bool}
    {bags : X → Bags} {d : X → List ℚ} {r : X → ℚ} {b : X → Bool}
    (hg : ComputableInPolyTime bags enc encBags) (hd : ComputableInPolyTime d enc encVec)
    (hr : ComputableInPolyTime r enc encRat) (hb : ComputableInPolyTime b enc encBool) :
    ComputableInPolyTime (fun x => pure (bags x) (d x) (r x) (b x)) enc encIds := by
  have hx := fst enc encUnary
  have hi := snd enc encUnary
  have h := fst (encProd enc encUnary) encUnary
  have hj := snd (encProd enc encUnary) encUnary
  have hu := listGetDWithInput ((hd.comp hx).comp h) hj 0
  have ht := (rat_le' hu ((hr.comp hx).comp h)).decide_eq' ((hb.comp hx).comp h)
  have hv := allWith ht id' (listGetDWithInput (hg.comp hx) hi [])
  exact filterWith hv id' (range.comp hg.length_list')

theorem ball_time : ComputableInPolyTime (fun p : Batch × Job => ball p.1 p.2)
    (encProd encBatch encJob) encOut := by
  have hx := fst encBatch encJob
  have hj := snd encBatch encJob
  have hd := listGetDWithInput hx.fst' hj.fst' []
  have hr := listGetDWithInput hd hj.snd'.fst' 0
  have hi := hj.snd'.snd'.fst'
  have hz := listGetDWithInput hx.snd' hi default
  have hb := hj.snd'.snd'.snd'
  have hu := pure_time hz.snd' hd hr hb
  have hw := pure_time hz.snd' hd hr (bool_not.comp hb)
  have hv := Guard.valid_time hz.fst'.fst' hz.fst'.snd'.fst' hu hw
  exact hv.ite (cons' ((const true).prod (hi.prod (hu.prod hw))) (const [])) (const [])

theorem inspect_time (B : Machine) :
    ComputableInPolyTime (fun p : Batch × ℕ => inspect B p.1 p.2)
      (encProd encBatch encUnary) encOut := by
  have hi := snd encBatch encUnary
  have hz := (judge_time B).comp
    (listGetDWithInput (fst encBatch encUnary).snd' hi default).fst'
  have ho := (const (encOut := encBool) true).prod (id' (encIn := encProd encUnary (encProd encIds encIds)))
  exact hz.fst'.ite (mapWith ho hi hz.snd') (const stopped)

theorem balls_time : ComputableInPolyTime balls encBatch encOut :=
  listTakeWithInput (flatMapWith ball_time id' jobs_time) (const 1)

theorem sites_time (B : Machine) : ComputableInPolyTime (sites B) encBatch encOut :=
  listTakeWithInput (flatMapWith (inspect_time B) id'
    (range.comp (id' (encIn := encBatch)).snd'.length_list')) (const 1)

theorem visit_time (B : Machine) : ComputableInPolyTime (visit B) encBatch encOut :=
  ite_decide (balls_time.length_list'.decide_eq' (const 0)) (sites_time B) balls_time

end ThinTrees.Runtime.Deletion.Visit
