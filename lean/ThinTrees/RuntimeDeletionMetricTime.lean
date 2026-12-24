module

public import ThinTrees.RuntimeDeletionMetric

@[expose] public section

/-! # Binary arithmetic for panel evaluation -/

namespace ThinTrees.Runtime.Deletion.Metric
open Form DenseLP.Binary Turing.MultiTapeTM ComputableInPolyTime

section Generic
variable {X : Type} {enc : X ↪ List Bool} {A : X → Table} {u v i j n t : X → ℕ}

theorem read_time (ha : ComputableInPolyTime A enc encTable)
    (hi : ComputableInPolyTime i enc encUnary) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => read (A x) (i x) (j x)) enc encRat :=
  listGetDWithInput (listGetDWithInput ha hi []) hj 0

theorem unit_time (hu : ComputableInPolyTime u enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => unit (u x) (i x)) enc encRat :=
  ite_decide (hu.decide_eq' (unary_succ.comp hi)) (const 1) (const 0)

theorem coord_time (hu : ComputableInPolyTime u enc encUnary)
    (hv : ComputableInPolyTime v enc encUnary) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => coord (u x) (v x) (i x)) enc encRat :=
  rat_sub' (unit_time hu hi) (unit_time hv hi)

theorem diagonal_time (hn : ComputableInPolyTime n enc encUnary)
    (ha : ComputableInPolyTime A enc encTable) (hu : ComputableInPolyTime u enc encUnary)
    (hv : ComputableInPolyTime v enc encUnary) :
    ComputableInPolyTime (fun x => diagonal (n x) (A x) (u x) (v x)) enc encRat := by
  have h := fst enc encUnary
  have hi := snd enc encUnary
  have h' := fst (encProd enc encUnary) encUnary
  have hj := snd (encProd enc encUnary) encUnary
  have hx := h.comp h'
  unfold diagonal
  apply rat_sum.comp
  apply listTabulate hn
  apply rat_sum.comp
  apply listTabulate (hn.comp h)
  exact rat_mul' (read_time (ha.comp hx) (hi.comp h') hj)
    (rat_mul' (coord_time (hu.comp hx) (hv.comp hx) hj)
      ((coord_time (hu.comp h) (hv.comp h) hi).comp h'))

theorem epsilon_time (hn : ComputableInPolyTime n enc encUnary)
    (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun x => Prices.epsilonQ (n x) (t x)) enc encRat := by
  have hc := rat_natCast.comp unary_to_binary
  exact rat_div' (const 1) (rat_mul'
    (rat_mul' (const 100) (rat_pow' (hc.comp (unary_succ.comp hn)) (const 2)))
    (hc.comp (unary_mul' ht hn)))

end Generic

theorem total_time : ComputableInPolyTime total encInput encTable := by
  have h := id' (encIn := encInput)
  have a := fst encInput encUnary
  have i := snd encInput encUnary
  have b := fst (encProd encInput encUnary) encUnary
  have j := snd (encProd encInput encUnary) encUnary
  have x := a.comp b
  let e := encProd (encProd encInput encUnary) encUnary
  have d := fst e encBlock
  have k := snd e encBlock
  unfold total
  apply listTabulate h.fst'
  apply listTabulate a.fst'
  refine rat_add' (read_time x.snd'.snd'.fst' (i.comp b) j) (rat_sum.comp ?_)
  exact mapWith (read_time k.snd'.snd' ((i.comp b).comp d) (j.comp d))
    id' x.snd'.snd'.snd'

theorem distances_time : ComputableInPolyTime distances encInput encTable := by
  have h := id' (encIn := encInput)
  have a := fst encInput encUnary
  have u := snd encInput encUnary
  have b := fst (encProd encInput encUnary) encUnary
  have v := snd (encProd encInput encUnary) encUnary
  have x := a.comp b
  unfold distances
  apply listTabulate (unary_succ.comp h.fst')
  apply listTabulate (unary_succ.comp a.fst')
  exact rat_add' (diagonal_time x.fst' (total_time.comp x) (u.comp b) v)
    (ite_decide ((u.comp b).decide_eq' v) (const 0) (epsilon_time x.fst' x.snd'.fst'))

theorem prices_time : ComputableInPolyTime prices encInput encVec := by
  have h := id' (encIn := encInput)
  have a := fst encInput encBlock
  have b := snd encInput encBlock
  have hc := rat_natCast.comp unary_to_binary
  exact mapWith (rat_mul' (hc.comp ((up_time 1 12).comp a.snd'.fst'))
    (diagonal_time a.fst' b.snd'.snd' b.fst' b.snd'.fst')) h h.snd'.snd'.snd'

end ThinTrees.Runtime.Deletion.Metric

namespace ThinTrees.Runtime.Deletion.Visit
open Refined Form DenseLP Turing.MultiTapeTM ComputableInPolyTime
open LeafLP (Order)

abbrev PanelInput := Metric.Input × List (List Entry)
abbrev encPanelInput := encProd Metric.encInput (encList (encList encEntry))

def assemble (x : PanelInput) : Input :=
  (x.1.2.1,x.2.map fun z => (Metric.distances x.1,z))

theorem assemble_time : ComputableInPolyTime assemble encPanelInput encInput := by
  have hx := fst Metric.encInput (encList (encList encEntry))
  have hl := snd Metric.encInput (encList (encList encEntry))
  have hp := fst Metric.encTable (encList encEntry)
  have hq := snd Metric.encTable (encList encEntry)
  exact hx.snd'.fst'.prod (mapWith (hp.prod hq) (Metric.distances_time.comp hx) hl)

variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  {A : Refined T} {R : Panel A.pool} (L : Order A.pool.Edge) (F : Refined.Menu R)
  (D : ∀ j, Refined.Matching (F.items j))

noncomputable def panelData : PanelInput :=
  (Metric.data L (dataQ R),List.ofFn fun j => List.ofFn fun i => entry (D j i) t)

theorem assemble_spec : assemble (panelData L F D) =
    requests F D (Prices.distQ (dataQ R)) := by
  simp only [assemble,panelData,Metric.distances_eq,List.map_ofFn,Function.comp_def]
  rfl

theorem panel_time (B : Machine) :
    RunsInPolyTime encPanelInput encOut (run B ∘ assemble) :=
  runs_iff.mpr ((run_time B).comp assemble_time)

theorem panel_spec (B : Machine) (hd : ∀ j, Refined.proper (F.items j) (D j)) :
    Sound A F.Passed ((run B ∘ assemble) (panelData L F D)) := by
  rw [Function.comp_apply,assemble_spec]
  refine run_spec _ _ _ _ hd ?_
  intro j i k
  rw [(F.items j).metric]
  exact (represents R).distance i k

end ThinTrees.Runtime.Deletion.Visit
