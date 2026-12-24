module

public import ThinTrees.RuntimeLeafProgram

@[expose] public section

/-! # Binary polynomial time for constructing a leaf LP

The tuple indices are unary counters, bounded by the number of
given entries plus one. The graph endpoints use the original binary
encoding. The row generation, including the capped rows, works
uniformly on all inputs.
-/

namespace ThinTrees.Runtime.LeafLP

open Turing.MultiTapeTM ComputableInPolyTime
open DenseLP.Binary (encVec encInstance)

variable {X : Type} {enc : X ↪ List Bool}

theorem product_time {A B : Type} {eA : A ↪ List Bool} {eB : B ↪ List Bool}
    {l : X → List A} {r : X → List B}
    (hl : ComputableInPolyTime l enc (encList eA))
    (hr : ComputableInPolyTime r enc (encList eB)) :
    ComputableInPolyTime (fun x => (l x).product (r x)) enc (encList (encProd eA eB)) := by
  unfold List.product
  apply flatMapWithInput hl
  exact mapWith (id' (encIn := encProd eA eB)) (snd enc eA) (hr.comp (fst enc eA))

variable {n m : X → ℕ}

theorem slots_time (hn : ComputableInPolyTime n enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) :
    ComputableInPolyTime (fun x => slots (n x) (m x)) enc (encList encSlot) :=
  product_time (range.comp hn) (product_time (range.comp hm) (range.comp hn))

theorem rowIds_time (hn : ComputableInPolyTime n enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) :
    ComputableInPolyTime (fun x => rowIds (n x) (m x)) enc (encList (encProd encUnary encSlot)) := by
  have hvs := range.comp hn
  have hes := range.comp hm
  have hjs := slots_time hn hm
  have hs := id' (encIn := encSlot)
  have hi := fst encUnary encUnary
  have hj := snd encUnary encUnary
  have h0 := const (encIn := encPair) (encOut := encUnary) 0
  have hz := const (encIn := encUnary) (encOut := encUnary) 0
  have hk (t : ℕ) := const (encIn := encPair) (encOut := encUnary) t
  exact listAppend' (((const 0).prod hs).map.comp hjs)
    (listAppend' (((const 1).prod hs).map.comp hjs)
      (listAppend' (((hk 2).prod (hi.prod (hj.prod h0))).map.comp (product_time hvs hes))
        (listAppend' (((hk 3).prod (hi.prod (h0.prod hj))).map.comp (product_time hvs hvs))
          (listAppend' (const [(4,0,0,0)])
            (((const 5).prod (hz.prod (id'.prod hz))).map.comp hes)))))

theorem rows_time (hn : ComputableInPolyTime n enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) :
    ComputableInPolyTime (fun x => rows (n x) (m x)) enc (encList encRow) :=
  product_time (rowIds_time hn hm) (const [false,true])

theorem scale_time : ComputableInPolyTime scale encRow encRat := by
  have ht := (fst (encProd encUnary encSlot) encBool).fst'
  exact ComputableInPolyTime.ite (snd _ _)
    (ite_decide (ht.decide_eq' (const 3)) (const 0) (const (-1)))
    (ite_decide (ht.decide_eq' (const 0)) (const 0) (const 1))

theorem rhs_time : ComputableInPolyTime (fun p : ℕ × Row => rhs p.1 p.2)
    (encProd encUnary encRow) encRat := by
  have hu := snd encUnary encRow
  have ht := hu.fst'.fst'
  have hn := rat_natCast.comp (unary_to_binary.comp (fst encUnary encRow))
  exact rat_mul' (scale_time.comp hu) (ite_decide (ht.decide_eq' (const 3)) (const 1)
    (ite_decide (ht.decide_eq' (const 4)) (rat_sub' (const 1) hn) (const 0)))

theorem edge_time : ComputableInPolyTime (fun p : (List Bool × Row) × ℕ =>
    edge p.1.1 p.1.2 p.2) (encProd (encProd encBits encRow) encUnary) encRat := by
  have hu := (fst (encProd encBits encRow) encUnary).snd'
  have hz := (fst (encProd encBits encRow) encUnary).fst'
  have hi := snd (encProd encBits encRow) encUnary
  have ht := hu.fst'.fst'
  have he := hu.fst'.snd'.snd'.fst'
  have hj := hi.decide_eq' he
  have hb := (bitsGetDWithInput hz hi false).decide_eq' (const true)
  exact ite_decide (decide_or (decide_and (ht.decide_eq' (const 2)) hj)
    (decide_or (ht.decide_eq' (const 4))
      (decide_and (ht.decide_eq' (const 5)) (decide_and hj hb))))
    (rat_neg' (scale_time.comp hu)) (const 0)

theorem aux_time : ComputableInPolyTime (fun p : (GraphData × Row) × Slot =>
    aux p.1.1 p.1.2 p.2) (encProd (encProd encGraphData encRow) encSlot) encRat := by
  have hu := (fst (encProd encGraphData encRow) encSlot).snd'
  have hg := (fst (encProd encGraphData encRow) encSlot).fst'
  have ha := snd (encProd encGraphData encRow) encSlot
  have ht := hu.fst'.fst'
  have hs := hu.fst'.snd'
  have hr := hs.fst'
  have he := hs.snd'.fst'
  have hv := hs.snd'.snd'
  have hw := unary_to_binary.comp hv
  have hp := listGetDWithInput hg.snd' he (0,0)
  have hin := decide_or (hv.decide_eq' hr) (decide_and (hw.decide_ne hp.fst') (hw.decide_ne hp.snd'))
  have h01 := decide_and
    (decide_or (ht.decide_eq' (const 0)) (decide_and (ht.decide_eq' (const 1)) hin))
    (ha.decide_eq' hs)
  have h2 := decide_and (ht.decide_eq' (const 2))
    (decide_and (ha.fst'.decide_eq' hr) (ha.snd'.fst'.decide_eq' he))
  have h3 := decide_and (ht.decide_eq' (const 3))
    (decide_and (ha.fst'.decide_eq' hr) (ha.snd'.snd'.decide_eq' hv))
  exact ite_decide (decide_or h01 (decide_or h2 h3)) (scale_time.comp hu) (const 0)

theorem program_time : ComputableInPolyTime program encInput encInstance := by
  have hx := id' (encIn := encInput)
  have hg := hx.fst'
  have hz := hx.snd'.fst'
  have hb := hx.snd'.snd'.fst'
  have hc := hx.snd'.snd'.snd'
  have hn := vertices_time.comp (hg.prod hb)
  have hm := hb.length_list'
  have hes := range.comp hm
  have hjs := slots_time hn hm
  have hrs := rows_time hn hm
  have hzero := (ComputableInPolyTime.map (const (encIn := encSlot) (encOut := encRat) 0)).comp hjs
  have hi := fst encInput encRow
  have hu := snd encInput encRow
  have hedges := mapWith edge_time ((hz.comp hi).prod hu) (hes.comp hi)
  have haux := mapWith aux_time ((hg.comp hi).prod hu) (hjs.comp hi)
  have hrows := mapWith (listAppend' hedges haux) hx hrs
  have hunit : ComputableInPolyTime (fun p : ℕ × ℕ => if p.2 = p.1 then (1:ℚ) else 0)
      encPair encRat := ite_decide (decide_eq' (snd _ _) (fst _ _)) (const 1) (const 0)
  have hix := fst encInput encUnary
  have hcaps := mapWith
    (listAppend' (mapWith hunit (snd encInput encUnary) (hes.comp hix)) (hzero.comp hix))
    hx hes
  exact (listAppend' hrows hcaps).prod
    ((listAppend' (mapWith rhs_time hn hrs) hb).prod (listAppend' (rat_neg.map.comp hc) hzero))

end ThinTrees.Runtime.LeafLP
