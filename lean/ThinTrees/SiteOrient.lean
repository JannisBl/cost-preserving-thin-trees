module

public import ThinTrees.Demand
public import ThinTrees.CostForest

@[expose] public section

/-! # Orienting the retained forests by bounded reachability

The least reachable vertex is the root of the component. Removing a
link and searching from its first endpoint tells which side contains
that root, so we orient the link from the opposite side.
-/

namespace ThinTrees.Site.Forests
open Finset CostLP

variable {n m t : ℕ} {P : Site n m} (F : Forests P t)

def links (i : Fin t) := univ.filter fun e => F.color e = i

theorem reach_constant (I : Finset (Fin P.ne)) (u : Fin (P.rank+1)) {e : Fin P.ne}
    (he : e ∈ I) :
    P.H.src e ∈ reach P.H I u (P.rank+1) ↔ P.H.dst e ∈ reach P.H I u (P.rank+1) := by
  let W := reach P.H I u (P.rank+1)
  have hs : step P.H I W = W := stable _ _ _
  change P.H.src e ∈ W ↔ P.H.dst e ∈ W
  constructor
  · intro hv
    exact hs ▸ (show P.H.dst e ∈ step P.H I W from
      mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨e,mem_filter.mpr ⟨he,hv⟩,rfl⟩)))
  intro hv
  exact hs ▸ (show P.H.src e ∈ step P.H I W from
    mem_union_right _ (mem_image.mpr ⟨e,mem_filter.mpr ⟨he,hv⟩,rfl⟩))

theorem reach_eq (i : Fin t) (u : Fin (P.rank+1)) :
    reach P.H (F.links i) u (P.rank+1) = F.component i u := by
  classical
  let W := reach P.H (F.links i) u (P.rank+1)
  ext v
  constructor
  · intro hv
    refine mem_filter.mpr ⟨mem_univ _,fun s hs => ?_⟩
    have aux (k : ℕ) (w : Fin (P.rank+1)) (hw : w ∈ reach P.H (F.links i) u k) :
        s w = s u := by
      induction k generalizing w with
      | zero => rw [show w = u by simpa [reach] using hw]
      | succ k ih =>
        simp only [reach,step,mem_union,mem_image,mem_filter] at hw
        rcases hw with (hw|⟨e,⟨he,hu⟩,rfl⟩)|⟨e,⟨he,hu⟩,rfl⟩
        · exact ih _ hw
        · exact (hs e (mem_filter.mp he).2).symm.trans (ih _ hu)
        exact (hs e (mem_filter.mp he).2).trans (ih _ hu)
    exact aux _ _ hv
  intro hv
  let s := fun w => decide (w ∈ W)
  have hs : F.Constant i s := by
    intro e he
    have hh := reach_constant (P := P) (F.links i) u (mem_filter.mpr ⟨mem_univ _,he⟩)
    simp only [s,W,hh]
  have he := (mem_filter.mp hv).2 s hs
  simpa [s,W,self_reach] using he

def least (i : Fin t) (u : Fin (P.rank+1)) :=
  (reach P.H (F.links i) u (P.rank+1)).min' ⟨u,self_reach _ _⟩

theorem least_eq (i u) : F.least i u = F.root i u := by
  unfold least root
  simp only [F.reach_eq]

def tailAt (e : Fin P.ne) :=
  let r := F.least (F.color e) (P.H.src e)
  let S := reach P.H ((F.links (F.color e)).erase e) (P.H.src e) (P.rank+1)
  if r ∈ S then P.H.dst e else P.H.src e

theorem tailAt_spec (e : Fin P.ne) : F.Toward e (F.tailAt e) := by
  let E := F.links (F.color e)
  let S := reach P.H (E.erase e) (P.H.src e) (P.rank+1)
  have ha : P.H.src e ∈ S := self_reach _ _
  have hb : P.H.dst e ∉ S := by
    have hf : Forest P.H E := by
      intro d hd
      obtain ⟨s,hc,hu⟩ := F.cut d
      refine ⟨s,hc,fun f h => hu f ?_⟩
      exact (mem_filter.mp h).2.trans (mem_filter.mp hd).2.symm
    exact (of_decide_eq_true (acyclic_iff.mpr hf : acyclic P.H E = true)) e
      (mem_filter.mpr ⟨mem_univ _,rfl⟩)
  have hd (d : Fin P.ne) (hc : F.color d = F.color e) (hne : d ≠ e) :
      P.H.src d ∈ S ↔ P.H.dst d ∈ S :=
    reach_constant (P := P) _ _ (mem_erase.mpr ⟨hne,mem_filter.mpr ⟨mem_univ _,hc⟩⟩)
  unfold tailAt
  rw [least_eq]
  by_cases hr : F.root (F.color e) (P.H.src e) ∈ S
  · rw [ite_eq_left hr]
    refine ⟨Or.inr rfl,fun v => decide (v ∉ S),by simp [hb],
      by simp only [← F.same_root,hr,not_true_eq_false,decide_false],fun d hc hcross => ?_⟩
    by_contra hne
    exact hcross (by simp only [hd d hc hne])
  rw [ite_eq_right hr]
  refine ⟨Or.inl rfl,fun v => decide (v ∈ S),by simp [ha],by simp [hr],fun d hc hcross => ?_⟩
  by_contra hne
  exact hcross (by simp only [hd d hc hne])

def rooted : Tails P t := by
  have hinj : Function.Injective (fun e => (F.color e,F.tailAt e)) := by
    intro e d he
    obtain ⟨hc,hv⟩ := Prod.mk.inj he
    exact F.unique (F.tailAt_spec e) (hv.symm ▸ F.tailAt_spec d) hc
  refine ⟨F.tailAt,fun e => (F.tailAt_spec e).1,fun W => ?_⟩
  have h : Set.MapsTo (fun e => (F.color e,F.tailAt e)) ↑(univ.filter fun e => F.tailAt e ∈ W)
      ↑((univ : Finset (Fin t)) ×ˢ W) := by
    intro e he
    exact mem_product.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩
  simpa only [card_product,card_univ,Fintype.card_fin] using
    card_le_card_of_injOn _ h hinj.injOn

end ThinTrees.Site.Forests
