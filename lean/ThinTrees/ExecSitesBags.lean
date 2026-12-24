module

public import ThinTrees.ExecSitesAddress

@[expose] public section

/-! # Vertex bags under restriction and contraction

The membership scan runs over original vertices. This lists the merged
bag in increasing vertex order even when its old bags interleave. -/

namespace ThinTrees.Runtime.ExecSites
open Turing.MultiTapeTM ComputableInPolyTime Finset
open Deletion.Visit (Bags encBags)
open Deletion.Round (ids ids_range removed_ids)
open TightSearch (left right left_eq right_eq other other_mask)

def bags {n d : ℕ} (B : Site.Bags n d) : Bags := List.ofFn fun i => ids (B.bag i)

def contains (b : Bool) (l : Bags) (s : List Bool) (i u : ℕ) : Bool :=
  (List.range l.length).any fun v =>
    (!b || s.getD v false) &&
      decide ((if b then left else right) s v = i) &&
      Deletion.removed (l.getD v []) u

def number (b : Bool) (s : List Bool) :=
  if b then (Augmentation.edges s).length else (Augmentation.edges (other s)).length + 1

def merge (b : Bool) (N : ℕ) (l : Bags) (s : List Bool) :=
  (List.range (number b s)).map fun i => (List.range N).filter (contains b l s i)

section Time
variable {X : Type} {enc : X ↪ List Bool} {l : X → Bags} {s : X → List Bool}
  {N i u : X → ℕ} (b : Bool)

theorem contains_time (hl : ComputableInPolyTime l enc encBags)
    (hs : ComputableInPolyTime s enc encBits) (hi : ComputableInPolyTime i enc encUnary)
    (hu : ComputableInPolyTime u enc encUnary) :
    ComputableInPolyTime (fun x => contains b (l x) (s x) (i x) (u x)) enc encBool := by
  have h := fst enc encUnary
  have hv := snd enc encUnary
  have hz := TightSearch.vertex_time b (hs.comp h) (unary_to_binary.comp hv)
  apply anyWithInput (range.comp hl.length_list')
  exact bool_and' (bool_and' (bool_or' (const (!b)) (bitsGetDWithInput (hs.comp h) hv false))
    (hz.decide_eq' (unary_to_binary.comp (hi.comp h))))
    (Deletion.removed_time (listGetDWithInput (hl.comp h) hv []) (hu.comp h))

theorem number_time : ComputableInPolyTime (number b) encBits encUnary := by
  cases b
  · exact unary_succ.comp (Augmentation.edges_time.comp TightSearch.other_time).length_list'
  · exact Augmentation.edges_time.length_list'

theorem merge_time (hn : ComputableInPolyTime N enc encUnary)
    (hl : ComputableInPolyTime l enc encBags) (hs : ComputableInPolyTime s enc encBits) :
    ComputableInPolyTime (fun x => merge b (N x) (l x) (s x)) enc encBags := by
  have h := fst enc encUnary
  have g := fst (encProd enc encUnary) encUnary
  unfold merge
  apply listTabulate ((number_time b).comp hs)
  apply filterWithInput (range.comp (hn.comp h))
  exact contains_time b (hl.comp g.fst') (hs.comp g.fst') g.snd' (snd _ _)

end Time

variable {n d : ℕ} (B : Site.Bags n d) {S : Finset (Fin d)} (hs : S.Nonempty)

theorem number_left (S : Finset (Fin d)) : number true (maskOf S) = S.card := by
  simp [number,Augmentation.edges_mask]

theorem number_right (S : Finset (Fin d)) : number false (maskOf S) = Sᶜ.card+1 := by
  simp [number,other_mask,Augmentation.edges_mask]

include hs

theorem merge_left :
    merge true (n+1) (bags B) (maskOf S) = bags (B.left (CostLP.numbering S hs)) := by
  rw [merge,number_left,tabulate_eq]
  apply congrArg List.ofFn
  funext i
  have h (a : Fin (n+1)) : contains true (bags B) (maskOf S) i.val a.val = true ↔
      a ∈ (B.left (CostLP.numbering S hs)).bag i := by
    simp only [contains,bags,List.length_ofFn,← LeafLP.Order.fin_map d,List.any_map,
      List.any_eq_true,LeafLP.Order.fin,List.mem_finRange,Function.comp_apply,
      Site.Bags.left,Site.Bags.merge,mem_biUnion,mem_filter,mask_lookup,lookup,
      Bool.and_eq_true,Bool.or_eq_true,Bool.not_true,true_and,false_or,
      Bool.false_eq_true,decide_eq_true_eq,ite_true,left_eq S hs,
      Fin.val_inj,removed_ids]
  rw [ids_range _ _ h,filter_mem_eq_inter,univ_inter]

theorem merge_right :
    merge false (n+1) (bags B) (maskOf S) = bags (B.right (CostLP.numbering S hs)) := by
  rw [merge,number_right,tabulate_eq]
  apply congrArg List.ofFn
  funext i
  have h (a : Fin (n+1)) : contains false (bags B) (maskOf S) i.val a.val = true ↔
      a ∈ (B.right (CostLP.numbering S hs)).bag i := by
    simp only [contains,bags,List.length_ofFn,← LeafLP.Order.fin_map d,List.any_map,
      List.any_eq_true,LeafLP.Order.fin,List.mem_finRange,Function.comp_apply,
      Site.Bags.right,Site.Bags.merge,mem_biUnion,mem_filter,mem_univ,mask_lookup,lookup,
      Bool.and_eq_true,Bool.or_eq_true,Bool.not_false,true_and,
      Bool.false_eq_true,true_or,decide_eq_true_eq,ite_false,right_eq S hs,
      Fin.val_inj,removed_ids]
  rw [ids_range _ _ h,filter_mem_eq_inter,univ_inter]

end ThinTrees.Runtime.ExecSites
