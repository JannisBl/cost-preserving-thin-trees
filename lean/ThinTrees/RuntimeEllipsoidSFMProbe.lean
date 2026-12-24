module

public import ThinTrees.RuntimeEllipsoidSFMData
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership

@[expose] public section

/-! # Uniform polynomial time for the integer Lovász probe

The value function has an explicit binary implementation on masks, with
the instance as a captured parameter. In particular, the proof pays for
query formation, integer arithmetic and the storage of all prefix values.
-/

namespace ThinTrees.RuntimeSFM
open RuntimeEllipsoid Turing.MultiTapeTM ComputableInPolyTime

abbrev encIndices := encList encUnary
abbrev encEntry := encProd encBits encIntBin
abbrev encEntries := encList encEntry
abbrev encProbe := encProd encBits encVec

variable {X : Type} {enc : X ↪ List Bool} {f : X → Value} {x : X → Vec}
    {j n : X → ℕ} {l : X → List ℕ} {A : X → List Entry}

theorem sorted_time : ComputableInPolyTime sorted encVec encIndices := by
  have hx := fst (encProd encVec encUnary) encUnary
  exact insertionSortWithInput (r := earlier) (range.comp (length_list encRat))
    (rat_le' (listGetDWithInput hx.fst' (snd _ _) 0) (listGetDWithInput hx.fst' hx.snd' 0))

theorem mask_time (hn : ComputableInPolyTime n enc encUnary)
    (hl : ComputableInPolyTime l enc encIndices) :
    ComputableInPolyTime (fun i => mask (n i) (l i)) enc encBits :=
  (bits_encList_polyTime encBool).2.comp (listTabulate
    (g := fun i j => decide (j ∈ l i)) hn (decide_mem (hl.comp (fst _ _)) (snd _ _)))

theorem masks_time (hn : ComputableInPolyTime n enc encUnary)
    (hl : ComputableInPolyTime l enc encIndices) :
    ComputableInPolyTime (fun i => masks (n i) (l i)) enc encLabels :=
  listTabulate (g := fun i t => mask (n i) ((l i).take t))
    (unary_add' (length_list' hl) (const 1))
    (mask_time (hn.comp (fst _ _)) (listTakeWithInput (hl.comp (fst _ _)) (snd _ _)))

theorem values_time {ls : X → Labels} (hl : ComputableInPolyTime ls enc encLabels)
    (hf : ComputableInPolyTime (fun q : X × Word => f q.1 q.2)
      (encProd enc encBits) encIntBin) :
    ComputableInPolyTime (fun i => values (f i) (ls i)) enc encEntries :=
  mapWithInput (f := fun i v => (v, f i v)) hl ((snd _ _).prod hf)

theorem best_time {z : X → Entry} (hz : ComputableInPolyTime z enc encEntry)
    (ha : ComputableInPolyTime A enc encEntries) :
    ComputableInPolyTime (fun i => best (z i) (A i)) enc encEntry := by
  have hr := (listReverse encEntry).comp ha
  have hx := snd encEntry encEntry
  have hy := fst encEntry encEntry
  have hstep : ComputableInPolyTime (fun q : Entry × Entry => prefer q.2 q.1)
      (encProd encEntry encEntry) encEntry :=
    ite_decide (condition := fun q : Entry × Entry => q.2.2 ≤ q.1.2)
      (intBin_le' hx.snd' hy.snd') hx hy
  simp only [best,List.foldr_eq_foldl_reverse]
  refine foldl_inv (step := fun y x => prefer x y) hr hz hstep
    (fun i x => x = z i ∨ x ∈ (A i).reverse) (fun i => .inl rfl) ?_
    (hz.polyBounded_length.add hr.polyBounded_length) ?_
  · intro i y x h hy
    unfold prefer
    split
    · exact .inr h
    · exact hy
  · intro i x h
    rcases h with rfl | h
    · exact Nat.le_add_right _ _
    exact (SizedListEncoding.length_elem_le (encA := encEntry)
      (encL := encEntries) _ x h).trans (Nat.le_add_left _ _)

theorem delta_time (hj : ComputableInPolyTime j enc encUnary)
    (hl : ComputableInPolyTime l enc encIndices)
    (ha : ComputableInPolyTime A enc encEntries) :
    ComputableInPolyTime (fun i => delta (j i) (l i) (A i)) enc encIntBin := by
  have hv := (zip encEntry encEntry).comp (ha.prod ((listTail encEntry).comp ha))
  have hz := (zip encUnary (encProd encEntry encEntry)).comp (hl.prod hv)
  have hx := snd enc (encProd encUnary (encProd encEntry encEntry))
  exact intBin_sum.comp (mapWithInput
    (f := fun (i : X) (q : ℕ × Entry × Entry) =>
      if q.1 == j i then q.2.2.2 - q.2.1.2 else 0) hz
    ((unary_beq hx.fst' (hj.comp (fst _ _))).ite
      (intBin_sub' hx.snd'.snd'.snd' hx.snd'.fst'.snd') (const 0)))

theorem greedy_time (hn : ComputableInPolyTime n enc encUnary)
    (hl : ComputableInPolyTime l enc encIndices)
    (hf : ComputableInPolyTime (fun q : X × Word => f q.1 q.2)
      (encProd enc encBits) encIntBin) :
    ComputableInPolyTime (fun i => greedy (f i) (n i) (l i)) enc encProbe := by
  have ha := values_time (masks_time hn hl) hf
  have hz := listHeadDWithInput ((listReverse encEntry).comp ha) (const ([],0))
  have hfirst := fst enc encUnary
  exact (best_time hz ha).fst'.prod (listTabulate
    (g := fun i k => (delta k (l i) (values (f i) (masks (n i) (l i))) : ℚ)) hn
    (rat_intCast.comp (delta_time (snd _ _) (hl.comp hfirst) (ha.comp hfirst))))

theorem outside_time (hx : ComputableInPolyTime x enc encVec)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun i => outside (x i) (j i)) enc encBool := by
  have h := listGetDWithInput hx hj 0
  exact bool_or.comp ((rat_lt' h (const 0)).prod (rat_lt' (const 1) h))

theorem axis_time (hx : ComputableInPolyTime x enc encVec)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun i => axis (x i) (j i)) enc encVec := by
  have hs : ComputableInPolyTime (fun i => if (x i).getD (j i) 0 < 0 then (-1:ℚ) else 1)
      enc encRat := ite_decide (condition := fun i => (x i).getD (j i) 0 < 0)
        (rat_lt' (listGetDWithInput hx hj 0) (const 0)) (const (-1)) (const 1)
  exact listTabulate
    (g := fun i k => if k == j i then (if (x i).getD (j i) 0 < 0 then (-1:ℚ) else 1) else 0)
    (length_list' hx) ((unary_beq (snd _ _) (hj.comp (fst _ _))).ite
      (hs.comp (fst _ _)) (const 0))

theorem empty_time (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun i => List.replicate (n i) false) enc encBits :=
  (bits_encList_polyTime encBool).2.comp (replicate hn (const false))

theorem probe_time (hx : ComputableInPolyTime x enc encVec)
    (hf : ComputableInPolyTime (fun q : X × Word => f q.1 q.2)
      (encProd enc encBits) encIntBin) :
    ComputableInPolyTime (fun i => probe (f i) (x i)) enc encProbe := by
  have hn := length_list' hx
  have hl := filterWithInput (test := fun i => outside (x i))
    (range.comp hn) (outside_time (hx.comp (fst _ _)) (snd _ _))
  exact ((listIsEmpty' encUnary).comp hl).ite (greedy_time hn (sorted_time.comp hx) hf)
    ((empty_time hn).prod (axis_time hx (listHeadDWithInput hl (const 0))))

end ThinTrees.RuntimeSFM
