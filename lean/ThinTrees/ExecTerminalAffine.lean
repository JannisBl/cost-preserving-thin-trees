module

public import ThinTrees.ExecTerminalLists

@[expose] public section

/-! # Polynomial time for the four contributions to each affine coefficient -/

namespace ThinTrees.ExecTerminal
open Turing.MultiTapeTM ComputableInPolyTime
open Runtime.PrizeWalk (Token encToken)
open Runtime.Halving (encForm)

variable {X : Type} {enc : X ↪ List Bool}
    {g a i : X → Token} {p t : X → Pair} {r : X → Tri}

theorem unit_time (hg : ComputableInPolyTime g enc encToken)
    (ha : ComputableInPolyTime a enc encToken) (hi : ComputableInPolyTime i enc encToken) :
    ComputableInPolyTime (fun x => unit (g x) (a x) (i x)) enc encRat :=
  ite_decide (ha.decide_eq' hg) (const 0) (ite_decide (hi.decide_eq' ha) (const 1) (const 0))

theorem col_time (hg : ComputableInPolyTime g enc encToken)
    (ht : ComputableInPolyTime t enc encPair) (hi : ComputableInPolyTime i enc encToken) :
    ComputableInPolyTime (fun x => col (g x) (t x) (i x)) enc encRat :=
  rat_sub' (unit_time hg ht.fst' hi) (unit_time hg ht.snd' hi)

theorem atPair_time (hg : ComputableInPolyTime g enc encToken)
    (hp : ComputableInPolyTime p enc encPair) (ht : ComputableInPolyTime t enc encPair) :
    ComputableInPolyTime (fun x => atPair (g x) (p x) (t x)) enc encRat :=
  rat_mul' (col_time hg ht hp.fst') (col_time hg ht hp.snd')

theorem atTri_time (hg : ComputableInPolyTime g enc encToken)
    (hp : ComputableInPolyTime p enc encPair) (ht : ComputableInPolyTime r enc encTri) :
    ComputableInPolyTime (fun x => atTri (g x) (p x) (r x)) enc encRat :=
  rat_sub' (rat_add' (atPair_time hg hp (ht.fst'.prod ht.snd'.fst'))
    (atPair_time hg hp ht.snd')) (atPair_time hg hp (ht.fst'.prod ht.snd'.snd'))

theorem chord_time : ComputableInPolyTime chord encUnary encPair :=
  (id'.prod (const false)).prod (id'.prod (const true))

theorem sum_time {Y : Type} {e : Y ↪ List Bool} {l : X → List Y} {v : X → Y → ℚ}
    (hl : ComputableInPolyTime l enc (encList e))
    (hv : ComputableInPolyTime (fun p : X × Y => v p.1 p.2) (encProd enc e) encRat) :
    ComputableInPolyTime (fun x => ((l x).map (v x)).sum) enc encRat :=
  rat_sum.comp (mapWithInput (f := v) hl hv)

theorem atMatrix_time {q : X → Task} {s : X → Sample}
    (hq : ComputableInPolyTime q enc encTask) (hp : ComputableInPolyTime p enc encPair)
    (hs : ComputableInPolyTime s enc encSample) :
    ComputableInPolyTime (fun x => atMatrix (q x) (p x) (s x)) enc encRat := by
  have hf := hq.fst'
  have hg := endPoint_time.comp hf
  have hw := hf.snd'.snd'.snd'.snd'
  have hl := Runtime.Augmentation.edges_time.comp hf.fst'.fst'
  have ht := triangles_time.comp hf.fst'.fst'
  have h := fst enc encUnary
  have hj := snd enc encUnary
  have hc := atPair_time (hg.comp h) (hp.comp h) (chord_time.comp hj)
  have hv := hq.snd'.comp h
  have hd := fromSlot_time hv (hs.comp h) (del_time.comp hj)
  have hk := fst enc encTri
  have ha := snd enc encTri
  have hx := fromSlot_time (hq.snd'.comp hk) (hs.comp hk) (mulT_time.comp ha)
  have hb := atTri_time (hg.comp hk) (hp.comp hk) ha
  unfold atMatrix
  dsimp only
  refine rat_sub' (rat_sub' (rat_add' (rat_mul' (rat_add' (const (1/2)) hw.fst') ?_)
    (rat_mul' hw.snd' ?_)) ?_) ?_
  · exact sum_time (v := fun x i => atPair (endPoint (q x).1) (p x) (chord i)) hl hc
  · exact sum_time (v := fun x => atPair (endPoint (q x).1) (p x)) hf.snd'.fst'
      (atPair_time (hg.comp (fst _ _)) (hp.comp (fst _ _)) (snd _ _))
  · apply sum_time hl
    exact rat_mul' (rat_sub' (one_time hv hj) hd) hc
  · apply sum_time ht
    exact rat_mul' hx hb

theorem entry_time {l : X → List Slot} {v : X → Sample → ℚ}
    (hl : ComputableInPolyTime l enc (encList encSlot))
    (hv : ComputableInPolyTime (fun p : X × Sample => v p.1 p.2) (encProd enc encSample) encRat) :
    ComputableInPolyTime (fun x => entry (l x) (v x)) enc RuntimeTerminal.encEntry := by
  have h0 := hv.comp (id'.prod (const zero))
  have hy := fst enc encSlot
  have hb := (const true (encOut := encBool)).prod (snd enc encSlot)
  unfold entry
  refine h0.prod ?_
  apply mapWithInput hl
  exact rat_sub' (h0.comp hy) (hv.comp (hy.prod hb))

end ThinTrees.ExecTerminal
