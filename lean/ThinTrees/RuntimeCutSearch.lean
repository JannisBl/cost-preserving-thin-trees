module

public import ThinTrees.RuntimeCutMasks

@[expose] public section

/-! # Choosing a tight proper set

Scan all ordered triples, including repetitions. Each triple gives a
minimum-cut shore. Retain exactly the tight proper nonsingletons and
take the least one in colex order, using an empty list for no split.
-/

namespace ThinTrees.Runtime.TightSearch
open Turing.MultiTapeTM ComputableInPolyTime
open CostLP CostLP.IntegerCut CostLP.IntegerCut.EK CostLP.IntegerCut.EK.Binary
open Finset Marginal

def triples (n : ℕ) : List Entry :=
  (List.range n).flatMap fun a =>
    (List.range n).flatMap fun b =>
      (List.range n).map fun c => (a,b,c)

def best (l : List (List Bool)) :=
  (l.filter fun s => l.all (fun t => decide (score s ≤ score t))).headD []

variable (U : UniformProgram)

def shores (z : Point) := (triples (vertices z)).map fun t => (cut U (z,t)).1

def options (z : Point) := (shores U z).filter (eligible z)

def select (z : Point) := best (options U z)

theorem triples_time : ComputableInPolyTime triples encUnary (encList encEntry) := by
  unfold triples
  have hx := fst encUnary encUnary
  have hi := snd encUnary encUnary
  have hy := fst (encProd encUnary encUnary) encUnary
  have hj := snd (encProd encUnary encUnary) encUnary
  have hz := fst (encProd (encProd encUnary encUnary) encUnary) encUnary
  have hk := snd (encProd (encProd encUnary encUnary) encUnary) encUnary
  apply flatMapWithInput ComputableInPolyTime.range
  apply flatMapWithInput (unary_range' hx)
  apply listTabulate (hx.comp hy)
  exact (unary_to_binary.comp ((hi.comp hy).comp hz)).prod
    ((unary_to_binary.comp (hj.comp hz)).prod (unary_to_binary.comp hk))

theorem best_time : ComputableInPolyTime best (encList encBits) encBits := by
  have hc := binary_le' (score_time.comp (fst encBits encBits))
    (score_time.comp (snd encBits encBits))
  have ha := allWith hc (snd (encList encBits) encBits) (fst (encList encBits) encBits)
  unfold best
  exact (headD []).comp (filterWithInput id' ha)

theorem shores_time : ComputableInPolyTime (shores U) encPoint (encList encBits) :=
  mapWithInput (triples_time.comp vertices_time) (cut_time U).fst'

theorem select_time : ComputableInPolyTime (select U) encPoint encBits :=
  best_time.comp (filterWithInput (shores_time U) eligible_time)

variable {n m : ℕ}

lemma mem_triples (t : Entry) : t ∈ triples n ↔ ∃ u : Closure.Triple n, triple u = t := by
  simp only [triples,List.mem_flatMap,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨a,ha,b,hb,c,hc,rfl⟩
    exact ⟨(⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩),rfl⟩
  rintro ⟨⟨a,b,c⟩,rfl⟩
  exact ⟨a,a.isLt,b,b.isLt,c,c.isLt,rfl⟩

abbrev oracle (m : ℕ) := routine edmondsKarp m

variable (G : Graph n m) (x : QVector m) (hn : n ≤ m+1)
include hn

theorem mem_shores (s : List Bool) :
    s ∈ shores U (point G x) ↔
      ∃ t : Closure.Triple n, maskOf (((oracle m).solve G x t).1) = s := by
  rw [shores,vertices_point G x hn,List.mem_map]
  constructor
  · rintro ⟨t,ht,h⟩
    obtain ⟨u,rfl⟩ := (mem_triples t).mp ht
    rw [cut_eq U G x u hn] at h
    exact ⟨u,h⟩
  rintro ⟨u,rfl⟩
  refine ⟨triple u,(mem_triples _).mpr ⟨u,rfl⟩,?_⟩
  rw [cut_eq U G x u hn]
  rfl

theorem mem_options (s : List Bool) :
    s ∈ options U (point G x) ↔
      ∃ W ∈ (oracle m).candidates G x, maskOf (ofColex W) = s := by
  rw [options,List.mem_filter,mem_shores U G x hn]
  constructor
  · rintro ⟨⟨t,rfl⟩,he⟩
    refine ⟨toColex (((oracle m).solve G x t).1),?_,rfl⟩
    exact mem_image.mpr ⟨_,mem_filter.mpr
      ⟨mem_image.mpr ⟨t,mem_univ _,rfl⟩,(eligible_mask G x _).mp he⟩,rfl⟩
  rintro ⟨W,hw,rfl⟩
  obtain ⟨V,hv,rfl⟩ := mem_image.mp hw
  obtain ⟨h,he⟩ := mem_filter.mp hv
  obtain ⟨t,_,rfl⟩ := mem_image.mp h
  exact ⟨⟨t,rfl⟩,(eligible_mask G x _).mpr he⟩

omit hn in
private lemma best_of_le {l : List (List Bool)} {w : List Bool} (hw : w ∈ l)
    (hmin : ∀ y ∈ l, score w ≤ score y) (hu : ∀ y ∈ l, score y ≤ score w → y = w) :
    best l = w := by
  let g := l.filter (fun s => l.all (fun t => decide (score s ≤ score t)))
  have h : w ∈ g := List.mem_filter.mpr ⟨hw,List.all_eq_true.mpr
    (fun y hy => decide_eq_true (hmin y hy))⟩
  have hg : g.headD [] ∈ g := by
    cases he : g with
    | nil => rw [he] at h; simp at h
    | cons => exact List.mem_cons_self
  obtain ⟨hy,ha⟩ := List.mem_filter.mp hg
  exact hu _ hy (of_decide_eq_true (List.all_eq_true.mp ha w hw))

theorem select_pick (h : ((oracle m).candidates G x).Nonempty) :
    select U (point G x) = maskOf ((oracle m).pick G x h).1 := by
  let C := (oracle m).candidates G x
  let W := C.min' h
  have hw : W ∈ C := min'_mem _ h
  refine best_of_le ((mem_options U G x hn _).mpr ⟨W,hw,rfl⟩) ?_ ?_
  · intro s hs
    obtain ⟨V,hv,rfl⟩ := (mem_options U G x hn _).mp hs
    exact (score_le (ofColex W) (ofColex V)).mpr (C.min'_le V hv)
  intro s hs he
  obtain ⟨V,hv,rfl⟩ := (mem_options U G x hn _).mp hs
  have hle : V ≤ W := (score_le (ofColex V) (ofColex W)).mp he
  have hvw : V = W := le_antisymm hle (C.min'_le V hv)
  rw [hvw]
  rfl

theorem select_empty (h : ¬ ((oracle m).candidates G x).Nonempty) :
    select U (point G x) = [] := by
  have hl : options U (point G x) = [] := by
    by_contra hne
    obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨V,hv,_⟩ := (mem_options U G x hn _).mp hy
    exact h ⟨V,hv⟩
  rw [select,hl]
  rfl

end ThinTrees.Runtime.TightSearch
