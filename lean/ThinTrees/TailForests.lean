module

public import ThinTrees.SiteUnion
public import ThinTrees.ComponentRank
public import ThinTrees.Branch

@[expose] public section

/-! # Recovering the individual forests from the stored density bound

The current site keeps the induced-edge bound after pruning. Edmonds'
union formula recovers a partition of its labelled links into forests.
An auxiliary star supplies a connected ambient graphic matroid even for
a disconnected input. Only original links enter the union problem.
-/

noncomputable section
namespace ThinTrees.Site
open Finset UnionRank

variable {n m t : ℕ} {P : Site n m}

/-- Each colour class is a forest. Deleting any one of its links
separates the endpoints by a cut with no other link of that colour. -/
structure Forests (P : Site n m) (t : ℕ) where
  color : Fin P.ne → Fin t
  cut (e : Fin P.ne) : ∃ s, P.H.Cross s e ∧
    ∀ d, color d = color e → P.H.Cross s d → d = e

private theorem union_of_density {r b : ℕ} {H : Graph (r+1) b} (hb : H.trees.Nonempty)
    (S : Finset (Fin b)) (ht : 0 < t)
    (hs : ∀ Y, (S ∩ H.inside Y).card ≤ t * (Y.card - 1)) :
    UnionOf H.trees t S := by
  obtain ⟨A,ha,hunion,F,he⟩ := max_union hb H.trees_exchange ht S
  obtain ⟨k,p,hp,hsub,hr⟩ := component_partition hb F
  let W := fun i => univ.filter fun v => p v = i
  have hW (i) : 1 ≤ (W i).card := by
    obtain ⟨v,hv⟩ := hp i
    exact card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
  have hsum : ∑ i, ((W i).card - 1) = baseRank H.trees F := by
    have hh : ∑ i, (W i).card = r+1 := by
      simp [W,sum_card_fiberwise_eq_card_filter]
    have heq : (∑ i, ((W i).card - 1)) + ∑ _i : Fin (k+1), 1 = ∑ i, (W i).card := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => Nat.sub_add_cancel (hW i)
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at heq
    omega
  let col := fun e => p (H.src e)
  have hsize : (S ∩ F).card ≤ t * baseRank H.trees F := by
    rw [← hsum,mul_sum,card_eq_sum_card_fiberwise (f := col) (t := univ) (by simp)]
    refine sum_le_sum fun i _ => le_trans (card_le_card ?_) (hs (W i))
    intro e h
    obtain ⟨he,hi⟩ := mem_filter.mp h
    obtain ⟨hs,hf⟩ := mem_inter.mp he
    have heq : p (H.src e) = p (H.dst e) :=
      by_contra fun h => mem_compl.mp (hsub (mem_filter.mpr ⟨mem_univ _,h⟩)) hf
    exact mem_inter.mpr ⟨hs,Graph.mem_inside.mpr ⟨mem_filter.mpr ⟨mem_univ _,hi⟩,
      mem_filter.mpr ⟨mem_univ _,heq.symm.trans hi⟩⟩⟩
  have hSA : S.card ≤ A.card := by
    rw [he,← card_inter_add_card_sdiff S F]
    exact Nat.add_le_add_right hsize _
  rwa [← eq_of_subset_of_card_le ha hSA]

theorem Sparse.forests (hs : P.Sparse t) : Nonempty (Forests P t) := by
  rcases Nat.eq_zero_or_pos t with ht | ht
  · have h0 := hs univ
    have h : P.H.inside univ = univ := by ext; simp
    rw [ht,zero_mul,h,card_univ,Fintype.card_fin] at h0
    have he (e : Fin P.ne) : False := (Nat.not_lt_of_ge h0) ((Nat.zero_le _).trans_lt e.isLt)
    exact ⟨fun e => (he e).elim,fun e => (he e).elim⟩
  let H : Graph (P.rank+1) (P.ne + (P.rank+1)) :=
    ⟨Fin.append P.H.src (fun _ => 0),Fin.append P.H.dst id⟩
  let f : Fin P.ne ↪ Fin (P.ne + (P.rank+1)) := Fin.castAddEmb _
  have src (e) : H.src (f e) = P.H.src e :=
    Fin.append_left P.H.src (fun _ : Fin (P.rank+1) => 0) e
  have dst (e) : H.dst (f e) = P.H.dst e :=
    Fin.append_left P.H.dst (id : Fin (P.rank+1) → _) e
  have hb : H.trees.Nonempty := by
    apply tree_exists
    intro s h
    obtain ⟨i,j,hh⟩ := h
    obtain ⟨v,hv⟩ : ∃ v, s 0 ≠ s v := by
      by_contra! h
      exact hh ((h i).symm.trans (h j))
    refine ⟨Fin.natAdd P.ne v,mem_univ _,?_⟩
    simpa only [H,Graph.Cross,Fin.append_right,id_eq] using hv
  let S := univ.map f
  have hS (Y) : (S ∩ H.inside Y).card ≤ t * (Y.card - 1) := by
    have hsub : S ∩ H.inside Y ⊆ (P.H.inside Y).map f := by
      intro e he
      obtain ⟨he,hi⟩ := mem_inter.mp he
      obtain ⟨d,_,rfl⟩ := mem_map.mp he
      rw [Graph.mem_inside,src,dst] at hi
      exact mem_map.mpr ⟨d,Graph.mem_inside.mpr hi,rfl⟩
    exact (card_le_card hsub).trans ((card_map _).le.trans (hs Y))
  obtain ⟨V,hV,hu⟩ := union_of_density hb S ht hS
  have hmem (e) : ∃ i, f e ∈ V i := by
    have hh : f e ∈ S := mem_map.mpr ⟨e,mem_univ _,rfl⟩
    have hp : 0 < ∑ i, mark (V i) (f e) := by rw [hu]; simp [mark,hh]
    obtain ⟨i,_,hi⟩ := sum_pos_iff.mp hp
    exact ⟨i,by by_contra h; simp [mark,h] at hi⟩
  choose color hc using hmem
  refine ⟨color,fun e => ?_⟩
  obtain ⟨T,hT,hsub⟩ := hV (color e)
  obtain ⟨s,hcross,hcut⟩ := hT.2 (f e) (hsub (hc e))
  rw [Graph.Cross,src,dst] at hcross
  refine ⟨s,hcross,fun d hd h => f.injective (hcut _ (hsub (hd ▸ hc d)) ?_)⟩
  rwa [Graph.Cross,src,dst]

end ThinTrees.Site
