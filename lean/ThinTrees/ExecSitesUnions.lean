module

public import ThinTrees.ExecSitesRecords

@[expose] public section

/-! # Maximum forest unions with unit capacities on a subset

Deleting unavailable labels before starting the transfers gives one
explicit copy for each permitted edge. Use the actual optimum value as
the common target for all decisions, then extract the forests greedily. -/

namespace ThinTrees.Runtime.ExecSites
open Turing.MultiTapeTM ComputableInPolyTime
open Marginal Rank Finset PackingAlgorithm
open Deletion.Partition (optimizer optimum step optimum_time step_time no_growth)

def unite (m : ℕ) (l : Face.Trees) :=
  (List.range m).map fun j => l.any fun w => w.getD j false

def forests (p : Transfer.Input) :=
  let a := Transfer.initial p
  let q := (step (optimum a))^[p.2.2.2.2.length] a
  q.2.2.2.1.map fun I => Rank.greedy forest ((p.1,[]),I)

def maximum (g : GraphData) (b : ℕ) (s : List Bool) :=
  unite s.length (forests (g,b,1,b,Repacking.keys s))

section Time

variable {X : Type} {enc : X ↪ List Bool} {g : X → GraphData} {b : X → ℕ}
  {s : X → List Bool} {l : X → Face.Trees}

theorem unite_time (hm : ComputableInPolyTime b enc encUnary)
    (hl : ComputableInPolyTime l enc Face.encTrees) :
    ComputableInPolyTime (fun x => unite (b x) (l x)) enc encBits := by
  have hv := fst (encProd enc encUnary) encBits
  unfold unite
  apply mapToBitsWithInput (range.comp hm)
  apply anyWithInput (hl.comp (fst enc encUnary))
  exact bitsGetDWithInput (snd _ _) hv.snd' false

theorem forests_time : ComputableInPolyTime forests Transfer.encInput Face.encTrees := by
  have h := id' (encIn := Transfer.encInput)
  have hz : ComputableInPolyTime (fun p => optimum (Transfer.initial p)) Transfer.encInput encIntBin :=
    optimum_time.comp Transfer.initial_time
  have hn := h.snd'.snd'.snd'.snd'.length_list'
  have hi := iterateWith_of_bounded_growth (step := step) hz hn Transfer.initial_time
    step_time (PolyBounded.const 0) (fun x => no_growth (optimum (Transfer.initial x)))
  have hg := h.fst'.prod (const (encOut := encList encRat) [])
  have hf := mapWith (greedy_time forest_time) hg hi.snd'.snd'.snd'.fst'
  unfold forests
  simpa only [Function.comp_def,id_eq] using hf

theorem maximum_time (hg : ComputableInPolyTime g enc encGraphData)
    (hb : ComputableInPolyTime b enc encUnary) (hs : ComputableInPolyTime s enc encBits) :
    ComputableInPolyTime (fun x => maximum (g x) (b x) (s x)) enc encBits :=
  unite_time (length_bits.comp hs) (forests_time.comp (hg.prod ((unary_to_binary.comp hb).prod
    ((const 1).prod (hb.prod (Repacking.keys_time.comp hs))))))

end Time

variable {n m b t K : ℕ} {H : Graph (n+1) m} {c : Fin m → ℕ}

theorem unite_eq (V : Family m b) :
    unite m (List.ofFn (fun i => maskOf (V i))) = maskOf (univ.biUnion V) := by
  rw [unite,tabulate_eq,maskOf]
  apply congrArg List.ofFn
  funext i
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_true,maskOf]

theorem forests_eq (hg : H.trees.Nonempty) (hb : 0 < b) (s : Label m) :
    forests (graph H,b,1,b,Repacking.keys (maskOf s)) =
      List.ofFn fun i => maskOf ((Partial.byTransfer (optimizer m b) H b (mark s)).1 i) := by
  have hc (i : Fin m) : mark s i ≤ 1 := by unfold mark; split <;> omega
  have h := (Partial.target_iff (optimizer m b) (U := empty m b) hg le_rfl hc).mp le_rfl
  have hl := Repacking.keys_eq s
  have hk := hl.1.trans (card_univ.trans (PackingAlgorithm.Copies.records (mark s)))
  simp only [forests,Transfer.initial_eq H hl,Deletion.Partition.optimum_eq H hg,hk,
    Deletion.Partition.fill_eq hg hb _ hc rfl h,List.map_ofFn,Function.comp_def,extract_eq hg]
  rfl

variable (o : Optimizer m t 1 K)

/-- The minimum value does not depend on which correct minimizer is
used, nor on whether its bound is the current or the original count. -/
theorem target_eq (hg : H.trees.Nonempty) (hb : b ≤ t) (V : Family m b)
    (hc : ∀ i, c i ≤ 1) :
    Partial.target (optimizer m b) H V c = Partial.target o H V c := by
  apply le_antisymm
  · exact (Partial.target_iff o hg hb hc).mpr
      ((Partial.target_iff (optimizer m b) hg le_rfl hc).mp le_rfl)
  · exact (Partial.target_iff (optimizer m b) hg le_rfl hc).mpr
      ((Partial.target_iff o hg hb hc).mp le_rfl)

theorem fill_eq (hg : H.trees.Nonempty) (hb : b ≤ t) (z k : ℕ) (V : Family m b)
    (hc : ∀ i, c i ≤ 1) :
    (Partial.fill (optimizer m b) H z k V c).1 = (Partial.fill o H z k V c).1 := by
  induction k generalizing V c with
  | zero => rfl
  | succ k ih =>
    have he (e : Fin m) : Partial.options (optimizer m b) H z V c e =
        Partial.options o H z V c e := by
      simp only [Partial.options,target_eq o hg hb _ (take_bound hc e)]
    simp only [Partial.fill,he]
    split
    · split
      · exact ih _ (take_bound hc _)
      · rfl
    · rfl

theorem maximum_eq (ho : o.partition = none) (hg : H.trees.Nonempty)
    (hb : b ≤ t) (hb' : 0 < b) (s : Label m) :
    maximum (graph H) b (maskOf s) = maskOf (Partial.keep o H b s).1 := by
  have hc (i : Fin m) : mark s i ≤ 1 := by unfold mark; split <;> omega
  simp only [maximum,mask_length,forests_eq hg hb',unite_eq,Partial.keep,Partial.pack,ho,
    Partial.byTransfer,target_eq o hg hb _ hc,fill_eq o hg hb _ _ _ hc]

end ThinTrees.Runtime.ExecSites
