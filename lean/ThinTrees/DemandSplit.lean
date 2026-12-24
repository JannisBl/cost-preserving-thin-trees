module

public import ThinTrees.DemandScale

@[expose] public section

/-! # Extracting the refinement from a failed metric test -/

noncomputable section
namespace ThinTrees.Site.Demand
open Finset

variable {n m t N : ℕ} {P : Site n m} {M : Demand P N} {A : Tails P t}
  {D : Finset (Fin (P.rank+1))}

namespace Metric

variable (L : Metric P) (C D : Finset (Fin (P.rank+1))) (r : ℝ)
    (π : Equiv.Perm (Fin (P.rank+1))) (f : Option (Fin (P.rank+1)) → Bool)

def shore (b : Bool) := univ.filter (fun i ↦ i ∉ D ∧ ¬ L.omits C r π i ∧ f (L.cluster C r π i) = b)

lemma shore_apart (b) : Disjoint (L.shore C D r π f b) (L.shore C D r π f (!b)) := by
  refine disjoint_left.mpr fun i hi hj ↦ ?_
  have hh := (mem_filter.mp hi).2.2.2.symm.trans (mem_filter.mp hj).2.2.2
  cases b <;> contradiction

lemma shore_cost (t : ℕ) (hd : D.card ≤ 1) (b : Bool) :
    let U := L.shore C D r π f b
    let W := L.shore C D r π f (!b)
    ((P.between U W).card : ℝ) + (t : ℝ) * ((U ∪ W)ᶜ.card - 1 : ℕ) ≤
      L.roundCost C D r π t := by
  intro U W
  have hlink : P.between U W ⊆ L.crossLinks C D r π := by
    intro e he
    have h := (mem_filter.mp he).2
    simp only [U,W,shore,mem_filter_univ] at h
    have hne : b ≠ !b := by cases b <;> decide
    simp only [crossLinks,live,mem_filter,mem_univ,true_and,cutLink]
    rcases h with ⟨⟨ha,hb,hc⟩,hd',he',hf⟩|⟨⟨ha,hb,hc⟩,hd',he',hf⟩
    · exact ⟨⟨ha,hd'⟩,hb,he',fun h ↦ hne (hc.symm.trans ((congrArg f h).trans hf))⟩
    exact ⟨⟨ha,hd'⟩,hb,he',fun h ↦ hne (hf.symm.trans ((congrArg f h.symm).trans hc))⟩
  have hnew : (U ∪ W)ᶜ ⊆ D ∪ L.newOmissions C D r π := by
    intro i hi
    by_cases h : i ∈ D
    · exact mem_union_left _ h
    refine mem_union_right _ (mem_filter.mpr ⟨mem_compl.mpr h,?_⟩)
    by_contra hn
    simp only [U,W,shore,mem_compl,mem_union,mem_filter_univ,h,hn,not_false_eq_true,true_and] at hi
    cases he : f (L.cluster C r π i) <;> cases b <;> simp [he] at hi
  have hm : (U ∪ W)ᶜ.card - 1 ≤ (L.newOmissions C D r π).card := by
    have := (card_le_card hnew).trans (card_union_le _ _)
    omega
  exact add_le_add (Nat.cast_le.mpr (card_le_card hlink))
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) (by positivity))

end Metric

private lemma enough_pure (hs : SmallLoss t) (ht : (tau t:ℝ) ≤ t)
    (hd : D.card ≤ 1) (X : Finset (Fin (P.rank+1))) {S : Finset (Fin N)} (hS : S.Nonempty)
    (hc : (t:ℝ) * X.card < loss t N S.card) :
    S.card ≤ 2 * (S \ M.touch A D X).card := by
  have hk := card_pos.mpr hS
  have hm := M.touch_bound A D hd X
  have hi := card_le_card (show S ∩ M.touch A D X ⊆ M.touch A D X from inter_subset_right)
  have hh := card_sdiff_add_card_inter S (M.touch A D X)
  by_contra! h
  have hk' : S.card ≤ 16*t*X.card := by
    rw [Nat.mul_assoc 4] at hm
    rw [Nat.mul_assoc 16]
    omega
  have hp : 0 < X.card := Nat.pos_of_ne_zero fun he ↦ by simp only [he,Nat.mul_zero] at hk'; omega
  have hbound := hs N S.card X.card hk (by simpa using card_le_univ S) hk'
  have hden : (1:ℝ) ≤ ⌈(X.card:ℝ)^(1/4:ℝ)⌉₊ :=
    (Real.one_le_rpow (by exact_mod_cast hp) (by norm_num : (0:ℝ) ≤ 1/4)).trans (Nat.le_ceil _)
  exact hc.not_ge (hbound.trans ((div_le_self (by positivity) hden).trans
    (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _))))

lemma split_with {L : Metric P} {S : Finset (Fin N)} {r : ℝ}
    {π : Equiv.Perm (Fin (P.rank+1))} (hs : SmallLoss t) (ht : (tau t:ℝ) ≤ t)
    (hd : D.card ≤ 1) (hS : S.Nonempty)
    (hb : L.roundCost (M.centers A D) D r π t < loss t N S.card)
    (hsep : ∀ i ∈ S, ¬ L.omits (M.centers A D) r π (M.term A D i true) →
        ¬ L.omits (M.centers A D) r π (M.term A D i false) →
        L.cluster (M.centers A D) r π (M.term A D i true) ≠
          L.cluster (M.centers A D) r π (M.term A D i false))
    (f : Option (Fin (P.rank+1)) → Bool)
    (hpaint : let C := M.centers A D
              let V := S \ M.touch A D (L.newOmissions C D r π)
              Paint.Run V (fun i => L.cluster C r π (M.term A D i true))
                (fun i => L.cluster C r π (M.term A D i false)) univ (fun _ => false) f) :
    let Y := L.shore (M.centers A D) D r π f
    let b := decide ((Y true).card ≤ (Y false).card)
    P.Test t (tau t) (Y b) (Y (!b)) := by
  let C := M.centers A D
  let X := L.newOmissions C D r π
  let V := S \ M.touch A D X
  let c := fun i b ↦ L.cluster C r π (M.term A D i b)
  have hp : S.card ≤ 2 * V.card := enough_pure hs ht hd X hS
    ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans_lt hb)
  have pure (i) (hi : i ∈ V) (b) : ¬ L.omits C r π (M.term A D i b) := by
    intro h
    have hv : M.term A D i b ∈ X := mem_filter.mpr
      ⟨mem_compl.mpr (A.switch_alive hd _),h⟩
    apply (mem_sdiff.mp hi).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    cases b
    · exact Or.inr hv
    exact Or.inl hv
  have hbip := Paint.Run.bound V (fun i ↦ c i true) (fun i ↦ c i false)
    (fun i hi ↦ hsep i (mem_sdiff.mp hi).1 (pure i hi _) (pure i hi _)) hpaint
  have hf : V.card ≤ 2 * (V.filter fun i => f (c i true) ≠ f (c i false)).card := by
    have h1 : (V.card:ℝ) * (1/2) ≤
        ((V.filter fun i => f (c i true) ≠ f (c i false)).card:ℝ) := by
      simpa only [Paint.value,Paint.score,mem_univ,notMem_empty,or_true,or_false,
        ite_true,ite_false,sum_const,nsmul_eq_mul,sum_boole] using hbip
    exact_mod_cast (show (V.card:ℝ) ≤
      2 * ((V.filter fun i => f (c i true) ≠ f (c i false)).card:ℝ) by linarith)
  let J := V.filter fun i ↦ f (c i true) ≠ f (c i false)
  let Y := L.shore C D r π f
  have hsize (b : Bool) : S.card ≤ 16 * t * (Y b).card := by
    have hsub : J ⊆ M.touch A D (Y b) := by
      intro i hi
      obtain ⟨hi,hne⟩ := mem_filter.mp hi
      have hmem (y) (hy : f (c i y) = b) : M.term A D i y ∈ Y b :=
        mem_filter.mpr ⟨mem_univ _,A.switch_alive hd _,pure i hi y,hy⟩
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      by_cases h : f (c i true) = b
      · exact Or.inl (hmem true h)
      have h' : f (c i false) = b := by
        revert h hne
        cases f (c i true) <;> cases f (c i false) <;> cases b <;> decide
      exact Or.inr (hmem false h')
    have hc := (card_le_card hsub).trans (M.touch_bound A D hd (Y b))
    change V.card ≤ 2 * J.card at hf
    rw [Nat.mul_assoc 4] at hc
    rw [Nat.mul_assoc 16]
    omega
  let b := decide ((Y true).card ≤ (Y false).card)
  have hle : (Y b).card ≤ (Y (!b)).card := by
    by_cases hc : (Y true).card ≤ (Y false).card
    · simp [b,hc]
    simpa [b,hc] using (le_of_not_ge hc)
  have hpos := card_pos.mpr hS
  have hu : 1 ≤ (Y b).card := by
    by_contra! h
    have hh := hsize b
    simp only [Nat.mul_zero,show (Y b).card = 0 by omega] at hh
    omega
  exact ⟨L.shore_apart C D r π f b,hu,hle,
    (L.shore_cost C D r π f t hd b).trans_lt (hb.trans_le
      (hs N S.card _ hpos (by simpa using card_le_univ S) (hsize b)))⟩

lemma split_long {L : Metric P} {S : Finset (Fin N)} {r : ℝ}
    {π : Equiv.Perm (Fin (P.rank+1))} (hs : SmallLoss t) (ht : (tau t:ℝ) ≤ t)
    (hd : D.card ≤ 1) (hS : S.Nonempty)
    (hb : L.roundCost (M.centers A D) D r π t < loss t N S.card)
    (hsep : ∀ i ∈ S, ¬ L.omits (M.centers A D) r π (M.term A D i true) →
        ¬ L.omits (M.centers A D) r π (M.term A D i false) →
        L.cluster (M.centers A D) r π (M.term A D i true) ≠
          L.cluster (M.centers A D) r π (M.term A D i false)) :
    ∃ U W, P.Test t (tau t) U W := by
  let C := M.centers A D
  let X := L.newOmissions C D r π
  let V := S \ M.touch A D X
  let c := fun i b ↦ L.cluster C r π (M.term A D i b)
  obtain ⟨f,hf⟩ := Paint.run_exists V (fun i => c i true) (fun i => c i false)
    univ (fun _ => false)
  exact ⟨_,_,split_with hs ht hd hS hb hsep f hf⟩

theorem failed_split (hN : 0 < N) (hs : SmallLoss t) (ht : (tau t:ℝ) ≤ t)
    (hd : D.card ≤ 1) (h : ¬ M.Pass A D) : ∃ U W, P.Test t (tau t) U W := by
  unfold Pass at h
  push Not at h
  obtain ⟨L,hf,hn,hl⟩ := h
  obtain ⟨S,r,π,hS,hcost,hsep⟩ := round hN hf hn hl
  exact split_long hs ht hd hS hcost hsep

end ThinTrees.Site.Demand
