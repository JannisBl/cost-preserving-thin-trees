module

public import ThinTrees.ExecTerminalAffine

@[expose] public section

/-! # Time to build and solve the grounded terminal problem

A single machine reads the raw program and the selected sign mask.
No precomputed matrices or externally numbered row lists are needed. -/

namespace ThinTrees.ExecTerminal
open Turing.MultiTapeTM ComputableInPolyTime
open Runtime.PrizeWalk (Token encToken)
open Runtime.Halving (encForm)

theorem scalar_table_time : ComputableInPolyTime
    (fun q : Task => (rowIds q.1.1.1).map fun r => entry (slots q.1.1.1) (atRow q.2 r))
      encTask (encList RuntimeTerminal.encEntry) := by
  have hw := (id' (encIn := encTask)).fst'.fst'.fst'
  have h := fst encTask encRow
  have hx := fst (encProd encTask encRow) encSample
  apply mapWithInput (rowIds_time.comp hw)
  apply entry_time (v := fun x : Task × Row => atRow x.1.2 x.2)
    (slots_time.comp (hw.comp h))
  exact atRow_time hx.fst'.snd' hx.snd' (snd _ _)

theorem matrix_table_time : ComputableInPolyTime
    (fun q : Task => (vertices q.1.1.1).map fun i => (vertices q.1.1.1).map fun j =>
      entry (slots q.1.1.1) (atMatrix q (i,j))) encTask RuntimeTerminal.encBlock := by
  have hw := (id' (encIn := encTask)).fst'.fst'.fst'
  have hv := vertices_time.comp hw
  have h := fst encTask encToken
  have ht := fst (encProd encTask encToken) encToken
  have hx := fst (encProd (encProd encTask encToken) encToken) encSample
  apply mapWithInput hv
  apply mapWithInput (hv.comp h)
  apply entry_time (v := fun x : (Task × Token) × Token => atMatrix x.1.1 (x.1.2,x.2))
    (slots_time.comp (hw.comp ht.fst'))
  exact atMatrix_time hx.fst'.fst' (hx.fst'.snd'.prod hx.snd') (snd _ _)

theorem assemble_time : ComputableInPolyTime assemble encTask RuntimeTerminal.encProgram := by
  have hw := (id' (encIn := encTask)).fst'.fst'.fst'
  exact scalar_table_time.prod (matrix_table_time.prod
    (range.comp (vertices_time.comp hw).length_list'))

theorem price_time : ComputableInPolyTime (fun p : Task × Slot => price p.1 p.2)
    (encProd encTask encSlot) encRat := by
  have hx := fst encTask encSlot
  have ha := snd encTask encSlot
  have hp := bitsGetDWithInput hx.snd' ha.snd'.fst' false
  have hi := idxOfWithInput (Runtime.Augmentation.edges_time.comp hx.fst'.fst'.fst') ha.snd'.fst'
  exact (bool_and' (bool_not.comp ha.fst') hp).ite
    (listGetDWithInput hx.fst'.fst'.snd' hi 0) (const 0)

theorem initial_time : ComputableInPolyTime (fun p : Task × Slot => initial p.1 p.2)
    (encProd encTask encSlot) encRat := by
  have hx := fst encTask encSlot
  have ha := snd encTask encSlot
  have hv := (vertices_time.comp hx.fst'.fst'.fst').length_list'
  have hn := rat_natCast.comp (unary_to_binary.comp hv)
  have ht := rat_div' (const 1) (rat_mul' (const 100) (rat_pow' hn (const 6)))
  exact (support_time hx.snd' ha).ite (ha.fst'.ite ht (const (3/4))) (const 0)

theorem instance_time : ComputableInPolyTime instanceOf encTask RuntimeTerminal.encInput := by
  have hq := id' (encIn := encTask)
  have hl := slots_time.comp hq.fst'.fst'.fst'
  have hc := hq.fst'.snd'.snd'.snd'.snd'
  have hp := mapWithInput (f := price) hl price_time
  have hi := mapWithInput (f := initial) hl initial_time
  have ha := mapToBitsWithInput (f := fun q : Task => support q.2) hl
    (support_time (fst encTask encSlot).snd' (snd _ _))
  exact assemble_time.prod (hp.prod (hi.prod (ha.prod (hc.snd'.prod
    (rat_div' (rat_pow' hc.fst' (const 2)) (const 4))))))

theorem retain_time (M : DenseLP.Machine) {X : Type} {enc : X ↪ List Bool}
    {f : X → Data} {s : X → List Bool} (hf : ComputableInPolyTime f enc encForm)
    (hs : ComputableInPolyTime s enc encBits) :
    ComputableInPolyTime (fun x => retain M (f x) (s x)) enc encBits := by
  have hx := (Runtime.runs_iff.mp (RuntimeTerminal.compute_time M)).comp
    (instance_time.comp (hf.prod hs))
  exact RuntimeRetained.finish_time (addresses_time.comp hf.fst'.fst') hx hs
    hf.snd'.snd'.snd'.snd'.fst'

theorem machine (M : DenseLP.Machine) :
    Runtime.RunsInPolyTime encTask encBits (fun q : Task => retain M q.1 q.2) :=
  Runtime.runs_iff.mpr (retain_time M (fst _ _) (snd _ _))

end ThinTrees.ExecTerminal
