module

public import ThinTrees.RuntimeDeletionRound
public import ThinTrees.RuntimeForest
public import ThinTrees.RuntimeTransfer
public import ThinTrees.SiteTailsAt

@[expose] public section

/-! # Orienting each forest toward its least component roots

The vertex count here is an explicit unary field. In particular this
construction also works for a forest with many isolated vertices. For
each edge, one search determines the root, and a second search with
the edge masked out determines which endpoint lies away from it.
-/

namespace ThinTrees.Runtime.Deletion.Orient
open Site Site.Forests Finset
open Turing.MultiTapeTM ComputableInPolyTime
open LeafLP (encPair)

abbrev Quotient := ℕ × List (ℕ × ℕ)
abbrev encQuotient := encProd encUnary encPairs
abbrev Walk := Quotient × List Bool
abbrev encWalk := encProd encQuotient encBits

def start (g : Quotient) (u : ℕ) :=
  (List.range g.1).map fun i => decide (i = u)

def spread (z : Walk) (w : List Bool) :=
  (List.range z.1.1).map fun v => w.getD v false ||
    (List.range z.1.2.length).any (Forest.adjacent z.1 z.2 w v)

def search (z : Walk) (u : ℕ) := (spread z)^[z.1.1] (start z.1 u)

def links (l : List ℕ) (e : ℕ) :=
  l.map fun i => decide (i = l.getD e 0)

def least (w : List Bool) := Transfer.first w.length fun j => w.getD j false

def tail (g : Quotient) (l : List ℕ) (e : ℕ) :=
  let p := g.2.getD e (0,0)
  let s := links l e
  let j := least (search (g,s) p.1)
  if (search (g,Forest.erase s e) p.1).getD j false then p.2 else p.1

def tails (g : Quotient) (l : List ℕ) :=
  (List.range g.2.length).map (tail g l)

section Time

variable {X : Type} {enc : X ↪ List Bool} {g : X → Quotient} {u : X → ℕ}

theorem binary_time : ComputableInPolyTime (fun g : Quotient => g) encQuotient encGraphData := by
  have hp := (unary_to_binary.comp (fst encUnary encUnary)).prod
    (unary_to_binary.comp (snd encUnary encUnary))
  have hh : ComputableInPolyTime id encPairs (encList (encProd encNat encNat)) := by
    simpa [Function.comp_def] using hp.map
  exact (unary_to_binary.comp (fst encUnary encPairs)).prod (hh.comp (snd encUnary encPairs))

theorem start_time (hg : ComputableInPolyTime g enc encQuotient)
    (hu : ComputableInPolyTime u enc encUnary) :
    ComputableInPolyTime (fun i => start (g i) (u i)) enc encBits := by
  unfold start
  apply mapToBitsWithInput (range.comp hg.fst')
  exact (snd enc encUnary).decide_eq' (hu.comp (fst enc encUnary))

theorem spread_time : ComputableInPolyTime (fun p : Walk × List Bool => spread p.1 p.2)
    (encProd encWalk encBits) encBits := by
  let e := encProd encWalk encBits
  have hz := fst encWalk encBits
  have hw := snd encWalk encBits
  have hp := fst e encUnary
  have hv := snd e encUnary
  have hb := fst (encProd e encUnary) encUnary
  have hi := snd (encProd e encUnary) encUnary
  unfold spread
  apply mapToBitsWithInput (range.comp hz.fst'.fst')
  apply bool_or' (bitsGetDWithInput (hw.comp hp) hv false)
  apply anyWithInput (range.comp (hz.fst'.snd'.length_list'.comp hp))
  exact Forest.adjacent_time (binary_time.comp ((hz.fst'.comp hp).comp hb))
    ((hz.snd'.comp hp).comp hb) ((hw.comp hp).comp hb) (hv.comp hb) hi

theorem search_time {z : X → Walk} (hz : ComputableInPolyTime z enc encWalk)
    (hu : ComputableInPolyTime u enc encUnary) :
    ComputableInPolyTime (fun i => search (z i) (u i)) enc encBits := by
  have hn := hz.fst'.fst'
  refine iterateWith (step := spread) hz hn (start_time hz.fst' hu)
    spread_time hn.polyBounded ?_
  intro a j _
  cases j with
  | zero => simp [start]
  | succ j => rw [Function.iterate_succ_apply']; simp [spread]

theorem links_time {l : X → List ℕ} (hl : ComputableInPolyTime l enc encIds)
    (hu : ComputableInPolyTime u enc encUnary) :
    ComputableInPolyTime (fun i => links (l i) (u i)) enc encBits := by
  unfold links
  apply mapToBitsWithInput hl
  exact (snd enc encUnary).decide_eq' ((listGetDWithInput hl hu 0).comp (fst enc encUnary))

theorem least_time : ComputableInPolyTime least encBits encUnary := by
  have hl := filterWith (bitsGetDWithInput (fst encBits encUnary) (snd encBits encUnary) false)
    id' (range.comp length_bits)
  exact (headD 0).comp hl

theorem tail_time :
    ComputableInPolyTime (fun p : (Quotient × List ℕ) × ℕ => tail p.1.1 p.1.2 p.2)
      (encProd (encProd encQuotient encIds) encUnary) encUnary := by
  have hg := (fst (encProd encQuotient encIds) encUnary).fst'
  have hl := (fst (encProd encQuotient encIds) encUnary).snd'
  have he := snd (encProd encQuotient encIds) encUnary
  have hp := listGetDWithInput hg.snd' he (0,0)
  have hs := links_time hl he
  have hj := least_time.comp (search_time (hg.prod hs) hp.fst')
  have hr := search_time (hg.prod (Forest.erase_time hs he)) hp.fst'
  exact (bitsGetDWithInput hr hj false).ite hp.snd' hp.fst'

theorem tails_time {l : X → List ℕ} (hg : ComputableInPolyTime g enc encQuotient)
    (hl : ComputableInPolyTime l enc encIds) :
    ComputableInPolyTime (fun i => tails (g i) (l i)) enc encIds := by
  simpa only [Function.comp_def,tails] using
    mapWith tail_time (hg.prod hl) (range.comp hg.snd'.length_list')

end Time

section Correctness

variable {n m t : ℕ} (G : Graph n m) (I : Finset (Fin m))

theorem spread_eq (W : Finset (Fin n)) :
    spread (graph G,maskOf I) (maskOf W) = maskOf (CostLP.step G I W) := by
  have hm : (graph G).2.length = m := List.length_ofFn
  simp only [spread,hm,show (graph G).1 = n from rfl,tabulate_eq]
  apply congrArg List.ofFn
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [Bool.or_eq_true,mask_lookup,decide_eq_true_eq,Forest.adjacent_eq,decide_eq_true_eq]
  simp only [CostLP.step,mem_union,mem_image,mem_filter,and_assoc,or_assoc]

theorem search_eq (u : Fin n) :
    search (graph G,maskOf I) u.val = maskOf (CostLP.reach G I u n) := by
  suffices ∀ k, (spread (graph G,maskOf I))^[k] (start (graph G) u.val) =
      maskOf (CostLP.reach G I u k) from this n
  intro k
  induction k with
  | zero =>
    simp only [start,show (graph G).1 = n from rfl,tabulate_eq,maskOf,Fin.val_inj,
      mem_singleton,Function.iterate_zero_apply,CostLP.reach]
  | succ k ih => rw [Function.iterate_succ_apply',ih,CostLP.reach,spread_eq]

theorem least_eq (h : I.Nonempty) : least (maskOf I) = (I.min' h).val := by
  rw [least,mask_length]
  exact Transfer.first_eq I h _ (fun i => by simp only [mask_lookup,decide_eq_true_eq])

variable {P : Site n m} (F : Forests P t)

def labels := List.ofFn fun e => (F.color e).val

theorem links_eq (e : Fin P.ne) : links (labels F) e.val = maskOf (F.links (F.color e)) := by
  simp only [links,labels,lookup,List.map_ofFn,Function.comp_def,Fin.val_inj,
    maskOf,Forests.links,mem_filter,mem_univ,true_and]

theorem tail_eq (e : Fin P.ne) : tail (graph P.H) (labels F) e.val = (F.tailAt e).val := by
  have hp : (graph P.H).2.getD e.val (0,0) = ((P.H.src e).val,(P.H.dst e).val) := lookup _ _ _
  have h := (show (CostLP.reach P.H (F.links (F.color e)) (P.H.src e) (P.rank+1)).Nonempty from
    ⟨_,CostLP.self_reach _ _⟩)
  simp only [tail,hp,links_eq,Forest.erase_eq,search_eq,least_eq _ h,mask_lookup,
    decide_eq_true_eq,Forests.tailAt,Forests.least]
  have move (q : Prop) [Decidable q] (i j : Fin (P.rank+1)) :
      (if q then i.val else j.val) = (if q then i else j).val := by split <;> rfl
  exact move _ _ _

theorem tails_eq : tails (graph P.H) (labels F) = List.ofFn fun e => (F.rooted.tail e).val := by
  simp only [tails,show (graph P.H).2.length = P.ne from List.length_ofFn,tabulate_eq,tail_eq]
  rfl

end Correctness
end ThinTrees.Runtime.Deletion.Orient
