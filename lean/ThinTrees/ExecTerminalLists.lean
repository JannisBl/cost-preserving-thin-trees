module

public import ThinTrees.ExecTerminalData

@[expose] public section

/-! # Time to enumerate ordered labels, endpoints, rows and triples -/

namespace ThinTrees.ExecTerminal
open Turing.MultiTapeTM ComputableInPolyTime
open Runtime.PrizeWalk (Token encToken)
open Runtime.LeafLP (product_time)
open Runtime.Halving (encForm)

theorem vertices_time : ComputableInPolyTime vertices encBits (encList encToken) :=
  product_time Runtime.Augmentation.edges_time (const (encOut := encList encBool) [false,true])

theorem triangles_time : ComputableInPolyTime triangles encBits (encList encTri) :=
  product_time vertices_time (product_time vertices_time vertices_time)

theorem del_time : ComputableInPolyTime del encUnary encSlot :=
  (const false).prod (id'.prod (const default))

theorem mulT_time : ComputableInPolyTime mulT encTri encSlot :=
  (const true).prod ((const 0).prod id')

theorem slots_time : ComputableInPolyTime slots encBits (encList encSlot) :=
  listAppend' (del_time.map.comp Runtime.Augmentation.edges_time) (mulT_time.map.comp triangles_time)

theorem rowIds_time : ComputableInPolyTime rowIds encBits (encList encRow) :=
  listAppend' (((const false).prod del_time).map.comp Runtime.Augmentation.edges_time)
    (((const true).prod id').map.comp slots_time)

theorem addresses_time : ComputableInPolyTime addresses encBits (encList encUnary) := by
  unfold addresses
  apply mapWithInput (range.comp length_bits)
  exact idxOfWithInput (slots_time.comp (fst _ _)) (del_time.comp (snd _ _))

theorem endPoint_time : ComputableInPolyTime endPoint encForm encToken := by
  have hf := id' (encIn := encForm)
  have hl := (fst encToken encToken).map.comp hf.snd'.fst'
  have hv := vertices_time.comp hf.fst'.fst'
  have h := bool_not.comp (ComputableInPolyTime.contains (hl.comp (fst encForm encToken))
    (snd encForm encToken))
  exact (headD default (encA := encToken)).comp
    (filterWithInput (test := fun (x : Data) (v : Token) => !(x.2.1.map Prod.fst).contains v) hv h)

theorem distinct_time :
    ComputableInPolyTime (fun t : Tri => decide (Midpoint.SDP.Distinct t)) encTri encBool := by
  have h := id' (encIn := encTri)
  unfold Midpoint.SDP.Distinct
  exact decide_and (h.fst'.decide_ne h.snd'.fst')
    (decide_and (h.snd'.fst'.decide_ne h.snd'.snd') (h.fst'.decide_ne h.snd'.snd'))

variable {X : Type} {enc : X ↪ List Bool}
    {s : X → List Bool} {a : X → Slot} {x : X → Sample} {i : X → ℕ}

theorem read_time (hx : ComputableInPolyTime x enc encSample)
    (ha : ComputableInPolyTime a enc encSlot) :
    ComputableInPolyTime (fun p => read (x p) (a p)) enc encRat :=
  (bool_and' hx.fst' (hx.snd'.decide_eq' ha)).ite (const 1) (const 0)

theorem support_time (hs : ComputableInPolyTime s enc encBits)
    (ha : ComputableInPolyTime a enc encSlot) :
    ComputableInPolyTime (fun p => support (s p) (a p)) enc encBool :=
  ha.fst'.ite (distinct_time.comp ha.snd'.snd') (bitsGetDWithInput hs ha.snd'.fst' false)

theorem fromSlot_time (hs : ComputableInPolyTime s enc encBits)
    (hx : ComputableInPolyTime x enc encSample) (ha : ComputableInPolyTime a enc encSlot) :
    ComputableInPolyTime (fun p => fromSlot (s p) (x p) (a p)) enc encRat :=
  (support_time hs ha).ite (read_time hx ha) (const 0)

theorem one_time (hs : ComputableInPolyTime s enc encBits)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun p => one (s p) (i p)) enc encRat :=
  (bitsGetDWithInput hs hi false).ite (const 1) (const 0)

theorem atRow_time {r : X → Row} (hs : ComputableInPolyTime s enc encBits)
    (hr : ComputableInPolyTime r enc encRow) (hx : ComputableInPolyTime x enc encSample) :
    ComputableInPolyTime (fun p => atRow (s p) (r p) (x p)) enc encRat := by
  have ha := hr.snd'
  have hv := fromSlot_time hs hx ha
  exact (bool_and' hr.fst' (bool_not.comp ha.fst')).ite
    (rat_sub' (one_time hs ha.snd'.fst') hv) hv

end ThinTrees.ExecTerminal
