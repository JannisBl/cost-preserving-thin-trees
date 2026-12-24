module

public import ThinTrees.ExecOracleMap

@[expose] public section

/-! # Adaptive value queries in the ellipsoid minimizer

Each prefix mask of the sorted coordinates is evaluated once in the
Lovász probe. The same oracle evaluates the incumbent and the proposed
new minimum. The ellipsoid state bound is uniform over all replies. -/

namespace ThinTrees.ExecOracle
open RuntimeEllipsoid RuntimeSFM SmoothedSDP.Ellipsoid Turing.MultiTapeTM ComputableInPolyTime

variable {X : Type} {ex : X ↪ Word} {f : Test → X → Value} {x : X → Vec} {m b : X → ℕ}

theorem probe_time (hx : ComputableInPolyTime x ex encVec)
    (hf : Relative (fun o (q : X × Word) => f o q.1 q.2)
      (encProd ex encBits) encIntBin) :
    Relative (fun o i => probe (f o i) (x i)) ex encProbe := by
  have hn := hx.length_list'
  have hl := masks_time hn (sorted_time.comp hx)
  have ha := Relative.mapWithInput (f := fun o i a => (a,f o i a)) hl
    ((Relative.pure (snd ex encBits)).prod hf)
  have hv := (Relative.pure hx).prod ha
  have hw := fst encVec encEntries
  have he := snd encVec encEntries
  have hm := hw.length_list'
  have hz := listHeadDWithInput ((listReverse encEntry).comp he) (const ([],0))
  have hfirst := fst (encProd encVec encEntries) encUnary
  have hg := (best_time hz he).fst'.prod (listTabulate
    (g := fun (i : Vec × List Entry) k => (delta k (sorted i.1) i.2 : ℚ)) hm
    (rat_intCast.comp (delta_time (snd _ _) (sorted_time.comp hfirst.fst') hfirst.snd')))
  have hu := filterWithInput (test := fun (i : Vec × List Entry) => outside i.1)
    (range.comp hm) (outside_time hfirst.fst' (snd _ _))
  exact hv.post (((listIsEmpty' encUnary).comp hu).ite hg
    ((empty_time hm).prod (axis_time hw (listHeadDWithInput hu (const 0)))))

theorem next_time (hm : ComputableInPolyTime m ex encUnary)
    (hb : ComputableInPolyTime b ex encUnary)
    (hf : Relative (fun o (q : X × Word) => f o q.1 q.2)
      (encProd ex encBits) encIntBin) :
    Relative (fun o (q : X × Acc) => next (m q.1) (b q.1) (f o q.1) q.2)
      (encProd ex encAcc) encAcc := by
  have hs := snd ex encAcc
  have hk := fst (encProd ex encAcc) encBits
  have ha := probe_time (f := fun o (q : X × Acc) => f o q.1) hs.fst'.fst'
    (hf.pre (hk.fst'.prod (snd _ _)))
  have hv := (Relative.pure (id' (encIn := encProd ex encAcc))).prod ha
  have hw := fst (encProd ex encAcc) encProbe
  have he := snd (encProd ex encAcc) encProbe
  have ht := bitsTakeWithInput he.fst' (hm.comp hw.fst')
  have hstep := step_time (hb.comp hw.fst') hw.snd'.fst'
    (fit_time hw.snd'.fst'.fst'.length_list' he.snd')
  have hc := (hf.pre (hw.fst'.prod hw.snd'.snd')).prod (hf.pre (hw.fst'.prod ht))
  have hd := snd (encProd (encProd ex encAcc) encProbe) (encProd encIntBin encIntBin)
  have hp := fst (encProd (encProd ex encAcc) encProbe) (encProd encIntBin encIntBin)
  have hu := (Relative.pure (id' (encIn := encProd (encProd ex encAcc) encProbe))).prod hc
  have hcmp := ite_decide (condition := fun z : ((X × Acc) × (Word × Vec)) × ℤ × ℤ =>
      z.2.1 ≤ z.2.2)
    (intBin_le' hd.fst' hd.snd') hp.fst'.snd'.snd' (ht.comp hp)
  have result := ((Relative.pure hstep).prod (hu.post hcmp)).comp hv
  simpa only [Function.comp_def,id_eq,next,RuntimeSFM.compare] using result

theorem minimize_time (hm : ComputableInPolyTime m ex encUnary)
    (hb : ComputableInPolyTime b ex encUnary)
    (hf : Relative (fun o (q : X × Word) => f o q.1 q.2)
      (encProd ex encBits) encIntBin) :
    Relative (fun o i => minimize (m i) (b i) (f o i)) ex encBits := by
  have hs := unary_add' (unary_add' hm hb) (const 4)
  have h := next_time hm hs hf
  have hi := (start_time hm hs).prod (empty_time hm)
  have hlen := (unary_add' (unary_add' (unary_mul' (const 2) (stateLength_time hm hs))
    (const 1)) hm).polyBounded
  have hr := Relative.iterateWith
    (step := fun o i => next (m i) (MoveSearch.SFM.scale (m i) (b i)) (f o i))
    (steps_time hm hs) hi h hlen (fun _ _ t ht => acc_bound _ _ _ t ht)
  simp only [minimize,search,Function.iterate_succ_apply']
  exact (h.comp ((Relative.pure id').prod hr)).snd'

theorem minValue_time {u : X → ℕ} (hm : ComputableInPolyTime m ex encUnary)
    (hu : ComputableInPolyTime u ex encNat)
    (hf : Relative (fun o (q : X × Word) => f o q.1 q.2)
      (encProd ex encBits) encIntBin) :
    Relative (fun o i => Runtime.Rank.minValue (m i) (u i) (f o i)) ex encIntBin :=
  hf.comp ((Relative.pure id').prod (minimize_time hm (binary_size.comp hu) hf))

end ThinTrees.ExecOracle
