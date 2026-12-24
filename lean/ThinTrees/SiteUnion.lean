module

public import ThinTrees.Assign

@[expose] public section

/-! # Edmonds' union formula for b copies of one matroid

The rank-transfer argument for integral tree packing permits any target
total number of independent elements. At unit capacities the assigned
independent sets are disjoint. Maximizing their union gives the minimum
of b times rank plus the number of remaining elements.
-/

noncomputable section
namespace ThinTrees.UnionRank
open Finset

variable {m b z : ℕ} {B : Set (Finset (Fin m))} {A S : Finset (Fin m)}

theorem assign_independent (hb : B.Nonempty) (hx : HasExchange B)
    (hpos : 0 < b) (U : Fin b → Finset (Fin m)) (c : Fin m → ℕ)
    (hg : AtLeast B U c z) :
    ∃ V : Fin b → Finset (Fin m), (∀ i, ∃ T ∈ B, V i ⊆ T) ∧
      (∀ d, (∑ j, mark (V j) d) ≤ (∑ j, mark (U j) d) + c d) ∧
      z ≤ ∑ i, (V i).card := by
  by_cases h : ∃ e, 0 < c e
  · obtain ⟨e,he⟩ := h
    obtain ⟨i,hi⟩ := transfer_to hb hx hg hpos he
    have ht : ∑ d, takeOne c e d < ∑ d, c d := by
      have := transfer_sum (fun _ : Fin m ↦ fun a ↦ a) c e (c e - 1)
      unfold takeOne
      omega
    obtain ⟨V,hv,hc,hz⟩ := assign_independent hb hx hpos (push U i e) (takeOne c e) hi
    exact ⟨V,hv,fun d ↦ (hc d).trans (use_bound U i d he),hz⟩
  · have hc (e) : c e = 0 := Nat.eq_zero_of_not_pos fun he ↦ h ⟨e,he⟩
    choose T ht he using fun i ↦ baseRank_attained hb (U i)
    refine ⟨fun i ↦ T i ∩ U i,fun i ↦ ⟨T i,ht i,inter_subset_left⟩,?_,?_⟩
    · intro d
      rw [hc,add_zero]
      apply sum_le_sum
      intro i _
      by_cases hd : d ∈ U i <;> simp [mark,hd]
      split <;> omega
    simpa [value,outside,hc,total,he] using hg ∅
termination_by ∑ e, c e

/-- Each element of A is used exactly once and each forest extends to
a basis. In a connected graphic matroid the bases are spanning trees. -/
def UnionOf (B : Set (Finset (Fin m))) (b : ℕ) (A : Finset (Fin m)) : Prop :=
  ∃ V : Fin b → Finset (Fin m), (∀ i, ∃ T ∈ B, V i ⊆ T) ∧
    ∀ e, ∑ j, mark (V j) e = mark A e

lemma UnionOf.rank (h : UnionOf B b A) (F : Finset (Fin m)) :
    (A ∩ F).card ≤ b * baseRank B F := by
  obtain ⟨V,hv,he⟩ := h
  rw [← sum_mark]
  simp only [← he]
  rw [sum_comm]
  calc
    _ ≤ ∑ _i : Fin b, baseRank B F := by
      apply sum_le_sum
      intro i _
      obtain ⟨T,ht,hs⟩ := hv i
      rw [sum_mark]
      exact (card_le_card (inter_subset_inter hs (Subset.refl _))).trans (baseRank_le ht _)
    _ = _ := by simp

lemma UnionOf.upper (h : UnionOf B b A) (hs : A ⊆ S) (F : Finset (Fin m)) :
    A.card ≤ b * baseRank B F + (S \ F).card := by
  rw [← card_inter_add_card_sdiff A F]
  exact Nat.add_le_add (h.rank F) (card_le_card (sdiff_subset_sdiff hs (Subset.refl _)))

theorem max_union (hb : B.Nonempty) (hx : HasExchange B) (hpos : 0 < b) (S : Finset (Fin m)) :
    ∃ A ⊆ S, UnionOf B b A ∧ ∃ F : Finset (Fin m),
      A.card = b * baseRank B F + (S \ F).card := by
  let w := fun F ↦ b * baseRank B F + (S \ F).card
  obtain ⟨F,_,hF⟩ := exists_min_image univ w univ_nonempty
  have hg : AtLeast B (fun _ : Fin b ↦ ∅) (mark S) (w F) := by
    intro U
    refine (hF U (mem_univ _)).trans ?_
    have he : outside (mark S) U = (S \ U).card := by
      unfold outside
      rw [show (∑ e, if e ∈ U then 0 else mark S e) = ∑ e ∈ Uᶜ, mark S e by
        rw [show Uᶜ = univ.filter (fun e ↦ e ∉ U) by ext; simp, sum_filter]; simp]
      rw [sum_mark,sdiff_eq_inter_compl]
    simp [w,value,total,he]
  obtain ⟨V,hV,hu,hz⟩ := assign_independent hb hx hpos _ _ hg
  let A := univ.biUnion V
  have hle (e) : (∑ j, mark (V j) e) ≤ mark S e := by simpa [mark] using hu e
  have hge (e) (he : e ∈ A) : 1 ≤ ∑ j, mark (V j) e := by
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp he
    simpa [mark,h] using (single_le_sum (f := fun j ↦ mark (V j) e) (fun _ _ ↦ Nat.zero_le _) hi)
  have hsub : A ⊆ S := by
    intro e he
    by_contra h
    have := (hge e he).trans (hle e)
    simp [mark,h] at this
  have he (e) : ∑ j, mark (V j) e = mark A e := by
    by_cases h : e ∈ A
    · have h' := hsub h
      simpa [mark,h,h'] using le_antisymm (hle e) (show mark S e ≤ ∑ j, mark (V j) e by
        simpa only [mark,ite_eq_left h'] using hge _ h)
    have hn (i) : e ∉ V i := fun he ↦ h (mem_biUnion.mpr ⟨i,mem_univ _,he⟩)
    simp [mark,h,hn]
  have hA : UnionOf B b A := ⟨V,hV,he⟩
  have heq : A.card = ∑ i, (V i).card := by
    calc
      _ = ∑ e, mark A e := by rw [sum_mark,inter_univ]
      _ = ∑ e, ∑ i, mark (V i) e := sum_congr rfl fun e _ ↦ (he e).symm
      _ = _ := by rw [sum_comm]; simp only [sum_mark,inter_univ]
  exact ⟨A,hsub,hA,F,le_antisymm (hA.upper hsub F) (hz.trans heq.ge)⟩

end ThinTrees.UnionRank
