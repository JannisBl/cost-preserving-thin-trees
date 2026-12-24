module

public import ThinTrees.RuntimeCutMasks
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership

@[expose] public section

/-! # Binary reachability and independence of a labelled edge set

Test an edge by deleting its label and marking vertices reached from
its source. Both orientations are scanned. Labels, rather than pairs
of endpoints, distinguish parallel edges. Loops fail the test already
at distance zero.
-/

namespace ThinTrees.Runtime.Forest
open Turing.MultiTapeTM ComputableInPolyTime
open Marginal Finset

abbrev Data := GraphData × List Bool
abbrev encData := encProd encGraphData encBits
abbrev encWalk := encProd encData encBits

def count (g : GraphData) := min (g.2.length + 1) g.1
def initial (g : GraphData) (u : ℕ) :=
  (List.range (count g)).map (fun i => decide (i = u))

def adjacent (g : GraphData) (s w : List Bool) (v i : ℕ) :=
  let e := g.2.getD i (0,0)
  s.getD i false &&
    ((w.getD e.1 false && decide (e.2 = v)) || (w.getD e.2 false && decide (e.1 = v)))

def spread (z : Data) (w : List Bool) :=
  (List.range (count z.1)).map fun v =>
    w.getD v false || (List.range z.1.2.length).any (adjacent z.1 z.2 w v)

def search (z : Data) (u : ℕ) :=
  (spread z)^[count z.1] (initial z.1 u)

def erase (s : List Bool) (i : ℕ) :=
  (List.range s.length).map (fun j => decide (j ≠ i) && s.getD j false)

def loopAt (z : Data) (i : ℕ) :=
  let e := z.1.2.getD i (0,0)
  z.2.getD i false && (search (z.1,erase z.2 i) e.1).getD e.2 false

def check (z : Data) := !((List.range z.1.2.length).any (loopAt z))

section Time
variable {α : Type} {ei : α ↪ List Bool} {g : α → GraphData} {s w : α → List Bool}
    {u v i : α → ℕ}

theorem count_time : ComputableInPolyTime count encGraphData encUnary :=
  binary_min_unary' (unary_succ.comp
    (length_list' (snd encNat (encList (encProd encNat encNat))))) (fst _ _)

theorem initial_time (hg : ComputableInPolyTime g ei encGraphData)
    (hu : ComputableInPolyTime u ei encNat) :
    ComputableInPolyTime (fun a => initial (g a) (u a)) ei encBits := by
  unfold initial
  apply mapToBitsWithInput (unary_range' (count_time.comp hg))
  exact (unary_to_binary.comp (snd ei encUnary)).decide_eq' (hu.comp (fst ei encUnary))

theorem adjacent_time (hg : ComputableInPolyTime g ei encGraphData)
    (hs : ComputableInPolyTime s ei encBits) (hw : ComputableInPolyTime w ei encBits)
    (hv : ComputableInPolyTime v ei encUnary) (hi : ComputableInPolyTime i ei encUnary) :
    ComputableInPolyTime (fun a => adjacent (g a) (s a) (w a) (v a) (i a)) ei encBool := by
  have he := listGetDWithInput hg.snd' hi (0,0)
  have hu := unary_to_binary.comp hv
  exact bool_and' (bitsGetDWithInput hs hi false)
    (bool_or' (bool_and' (listGetD_binary false hw he.fst') (he.snd'.decide_eq' hu))
      (bool_and' (listGetD_binary false hw he.snd') (he.fst'.decide_eq' hu)))

theorem spread_time : ComputableInPolyTime (fun p : Data × List Bool => spread p.1 p.2)
    encWalk encBits := by
  have hz := fst encData encBits
  have hw := snd encData encBits
  have hp := fst encWalk encUnary
  have hv := snd encWalk encUnary
  have hb := fst (encProd encWalk encUnary) encUnary
  have hi := snd (encProd encWalk encUnary) encUnary
  unfold spread
  apply mapToBitsWithInput (unary_range' (count_time.comp hz.fst'))
  apply bool_or' (bitsGetDWithInput (hw.comp hp) hv false)
  apply anyWithInput (unary_range' (hz.fst'.snd'.length_list'.comp hp))
  exact adjacent_time ((hz.fst'.comp hp).comp hb) ((hz.snd'.comp hp).comp hb)
    ((hw.comp hp).comp hb) (hv.comp hb) hi

theorem search_time {z : α → Data} (hz : ComputableInPolyTime z ei encData)
    (hu : ComputableInPolyTime u ei encNat) :
    ComputableInPolyTime (fun a => search (z a) (u a)) ei encBits := by
  have hc := count_time.comp hz.fst'
  refine iterateWith (step := spread) hz hc (initial_time hz.fst' hu)
    spread_time hc.polyBounded ?_
  intro a j _
  cases j with
  | zero => simp [initial]
  | succ j => rw [Function.iterate_succ_apply']; simp [spread]

theorem erase_time (hs : ComputableInPolyTime s ei encBits)
    (hi : ComputableInPolyTime i ei encUnary) :
    ComputableInPolyTime (fun x => erase (s x) (i x)) ei encBits := by
  have hj := snd ei encUnary
  have hx := fst ei encUnary
  unfold erase
  apply mapToBitsWithInput (unary_range' (length_bits.comp hs))
  refine bool_and' ?_ (bitsGetDWithInput (hs.comp hx) hj false)
  exact ComputableInPolyTime.decide_not (hj.decide_eq' (hi.comp hx))

theorem check_time : ComputableInPolyTime check encData encBool := by
  have hz := fst encData encUnary
  have hi := snd encData encUnary
  have he := listGetDWithInput hz.fst'.snd' hi (0,0)
  have hr := search_time (hz.fst'.prod (erase_time hz.snd' hi)) he.fst'
  unfold check
  refine bool_not.comp ?_
  apply anyWithInput (unary_range' (fst encGraphData encBits).snd'.length_list')
  exact bool_and' (bitsGetDWithInput hz.snd' hi false)
    (listGetD_binary false hr he.snd')

end Time

variable {n m : ℕ} (G : Graph n m) (I : Label m) (hn : n ≤ m+1)

lemma count_graph (hn : n ≤ m+1) : count (graph G) = n := by
  simp [count,graph,hn]

lemma initial_eq (hn : n ≤ m+1) (u : Fin n) :
    initial (graph G) u.val = maskOf ({u} : Finset (Fin n)) := by
  simp only [initial,count_graph G hn,tabulate_eq,maskOf,Fin.val_inj,mem_singleton]

lemma adjacent_eq (W : Finset (Fin n)) (v : Fin n) :
    (List.range m).any (adjacent (graph G) (maskOf I) (maskOf W) v.val) = true ↔
      (∃ i ∈ I, G.src i ∈ W ∧ G.dst i = v) ∨
      (∃ i ∈ I, G.dst i ∈ W ∧ G.src i = v) := by
  have h (i : Fin m) : adjacent (graph G) (maskOf I) (maskOf W) v.val i.val = true ↔
      i ∈ I ∧ ((G.src i ∈ W ∧ G.dst i = v) ∨ (G.dst i ∈ W ∧ G.src i = v)) := by
    simp only [adjacent,graph,lookup,mask_lookup,Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq,Fin.val_inj]
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i,hi,ha⟩
    let j : Fin m := ⟨i,List.mem_range.mp hi⟩
    obtain ⟨hi,hj|hj⟩ := (h j).mp ha
    · exact .inl ⟨j,hi,hj⟩
    · exact .inr ⟨j,hi,hj⟩
  rintro (⟨i,hi,hu⟩|⟨i,hi,hu⟩)
  · exact ⟨i,List.mem_range.mpr i.isLt,(h i).mpr ⟨hi,.inl hu⟩⟩
  · exact ⟨i,List.mem_range.mpr i.isLt,(h i).mpr ⟨hi,.inr hu⟩⟩

lemma spread_eq (hn : n ≤ m+1) (W : Finset (Fin n)) :
    spread (graph G,maskOf I) (maskOf W) = maskOf (CostLP.step G I W) := by
  have hm : (graph G).2.length = m := List.length_ofFn
  simp only [spread,hm,count_graph G hn,tabulate_eq]
  apply congrArg List.ofFn
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [Bool.or_eq_true,mask_lookup,decide_eq_true_eq,adjacent_eq,decide_eq_true_eq]
  simp only [CostLP.step,mem_union,mem_image,mem_filter,and_assoc,or_assoc]

lemma search_eq (hn : n ≤ m+1) (u : Fin n) :
    search (graph G,maskOf I) u.val = maskOf (CostLP.reach G I u n) := by
  have h (k : ℕ) : (spread (graph G,maskOf I))^[k] (initial (graph G) u.val) =
      maskOf (CostLP.reach G I u k) := by
    induction k with
    | zero => exact initial_eq G hn u
    | succ k ih => rw [Function.iterate_succ_apply',ih,CostLP.reach,spread_eq G I hn]
  exact (congrArg (fun k => (spread (graph G,maskOf I))^[k] (initial (graph G) u.val))
    (count_graph G hn)).trans (h n)

lemma erase_eq (i : Fin m) : erase (maskOf I) i.val = maskOf (I.erase i) := by
  simp only [erase,mask_length,tabulate_eq,mask_lookup]
  apply congrArg List.ofFn
  funext j
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,mem_erase,ne_eq,Fin.val_inj]

lemma loopAt_eq (hn : n ≤ m+1) (i : Fin m) :
    loopAt (graph G,maskOf I) i.val = true ↔
      i ∈ I ∧ G.dst i ∈ CostLP.reach G (I.erase i) (G.src i) n := by
  have he : (graph G).2.getD i.val (0,0) = ((G.src i).val,(G.dst i).val) := lookup _ _ _
  simp only [loopAt,he,mask_lookup,erase_eq,search_eq G _ hn,Bool.and_eq_true,decide_eq_true_eq]

theorem check_eq (hn : n ≤ m+1) :
    check (graph G,maskOf I) = CostLP.acyclic G I := by
  have hm : (graph G).2.length = m := List.length_ofFn
  apply Bool.eq_iff_iff.mpr
  simp only [check,hm,Bool.not_eq_true',← Bool.not_eq_true,List.any_eq_true,CostLP.acyclic,
    decide_eq_true_eq]
  constructor
  · intro h i hi hr
    exact h ⟨i,List.mem_range.mpr i.isLt,(loopAt_eq G I hn i).mpr ⟨hi,hr⟩⟩
  · rintro h ⟨i,hi,ha⟩
    let j : Fin m := ⟨i,List.mem_range.mp hi⟩
    obtain ⟨hI,hr⟩ := (loopAt_eq G I hn j).mp ha
    exact h _ hI hr

end ThinTrees.Runtime.Forest
