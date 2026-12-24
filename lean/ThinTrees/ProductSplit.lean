module

public import ThinTrees.ProductFace

@[expose] public section

/-!
# Restriction and contraction of a tight vertex set

The restriction has vertices in U. In the contraction the new vertex 0
represents U. Edge labels are kept throughout, with the unused ones given
zero mass and omitted when enumerating the terminal factors.
-/

noncomputable section
namespace ThinTrees.Decomposition
open Finset

variable {n m d : ℕ} {G : Graph n m} {x : EdgeVec m} {U : Finset (Fin n)}

def mask (A : Finset (Fin m)) (x : EdgeVec m) : EdgeVec m := fun e ↦ if e ∈ A then x e else 0

lemma mask_nonneg (A : Finset (Fin m)) (hx : ∀ e, 0 ≤ x e) (e : Fin m) :
    0 ≤ mask A x e := by unfold mask; split <;> simp [hx]

lemma mask_sum (A T : Finset (Fin m)) (x : EdgeVec m) :
    ∑ e ∈ T, mask A x e = ∑ e ∈ T ∩ A, x e := by
  rw [← filter_mem_eq_inter, sum_filter]
  rfl

lemma mask_add (A : Finset (Fin m)) (x : EdgeVec m) :
    mask A x + mask Aᶜ x = x := by
  ext e
  by_cases h : e ∈ A <;> simp [mask, h]

def quotient (G : Graph n m) (r : Fin n → Fin d) : Graph d m :=
  ⟨r ∘ G.src, r ∘ G.dst⟩

structure Split (U : Finset (Fin n)) where
  left : Fin n → Fin U.card
  right : Fin n → Fin (Uᶜ.card+1)
  left_onto : ∀ i, ∃ v ∈ U, left v = i
  left_inj : Set.InjOn left ↑U
  right_onto : Function.Surjective right
  right_inj : Set.InjOn right ↑Uᶜ
  right_zero : ∀ v, right v = 0 ↔ v ∈ U

lemma split_exists (hu : U.Nonempty) : Nonempty (Split U) := by
  obtain ⟨a, ha⟩ := hu
  let L := fun v ↦ U.equivFin (if h : v ∈ U then ⟨v,h⟩ else ⟨a,ha⟩)
  let R := fun v ↦ if h : v ∈ Uᶜ then (Uᶜ.equivFin ⟨v,h⟩).succ else 0
  refine ⟨⟨L, R, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i
    obtain ⟨v,rfl⟩ := U.equivFin.surjective i
    exact ⟨v, v.property, by simp [L, v.property]⟩
  · intro v hv w hw he
    change v ∈ U at hv
    change w ∈ U at hw
    simp [L,hv,hw] at he
    exact he
  · intro i
    cases i using Fin.cases with
    | zero => exact ⟨a, by simp [R,ha]⟩
    | succ j =>
      obtain ⟨v,rfl⟩ := Uᶜ.equivFin.surjective j
      exact ⟨v, by simp only [R, dite_eq_left v.property]⟩
  · intro v hv w hw he
    change v ∈ Uᶜ at hv
    change w ∈ Uᶜ at hw
    simp only [R, dite_eq_left hv, dite_eq_left hw, Fin.succ_inj, EmbeddingLike.apply_eq_iff_eq,
      Subtype.mk.injEq] at he
    exact he
  · intro v
    by_cases hv : v ∈ U <;> simp [R,hv]

namespace Split

variable (P : Split U)

/-- The restriction inherits all rank inequalities on subsets of U. -/
lemma left_feasible (desc : SpanningPolytopeDescription) (hn : 0 < n)
    (hx : x ∈ G.poly) (ht : Tight G x U) :
    mask (G.inside U) x ∈ (quotient G P.left).poly := by
  obtain ⟨hxn, _, hxw⟩ := (desc G hn _).mp hx
  refine (desc _ (by have := ht.1; omega) _).mpr ⟨mask_nonneg _ hxn, ?_, ?_⟩
  · rw [mask_sum, univ_inter, ht.2.2]
  intro W hW
  let S := U.filter (fun v ↦ P.left v ∈ W)
  have hs : S.Nonempty := by
    obtain ⟨i,hi⟩ := hW
    obtain ⟨v,hv,he⟩ := P.left_onto i
    exact ⟨v, mem_filter.mpr ⟨hv, he.symm ▸ hi⟩⟩
  have hc : S.card ≤ W.card := card_le_card_of_injOn P.left
    (fun _ h ↦ (mem_filter.mp h).2)
    (P.left_inj.mono (show (↑S:Set (Fin n)) ⊆ ↑U from filter_subset _ _))
  have he : (quotient G P.left).inside W ∩ G.inside U = G.inside S := by
    ext e
    simp only [mem_inter, Graph.mem_inside, quotient, Function.comp_apply, S, mem_filter]
    tauto
  rw [mask_sum, he]
  exact (hxw S hs).trans (by gcongr)

/-- Pull a contracted set back to V. If it contains vertex zero, remove
the tight mass of U before applying the rank inequality. -/
lemma right_feasible (desc : SpanningPolytopeDescription) (hn : 0 < n)
    (hx : x ∈ G.poly) (ht : Tight G x U) :
    mask (G.inside U)ᶜ x ∈ (quotient G P.right).poly := by
  obtain ⟨hxn,hxt,hxw⟩ := (desc G hn _).mp hx
  refine (desc _ (by omega) _).mpr ⟨mask_nonneg _ hxn, ?_, ?_⟩
  · rw [mask_sum, univ_inter]
    have hc : (Uᶜ.card:ℝ) + U.card = n := by exact_mod_cast
      (show Uᶜ.card + U.card = n by simp)
    push_cast
    linarith only [sum_compl_add_sum (G.inside U) x, ht.2.2, hxt, hc]
  intro W hW
  let S := univ.filter fun v ↦ P.right v ∈ W
  have hs : S.Nonempty := by
    obtain ⟨i,hi⟩ := hW
    obtain ⟨v,rfl⟩ := P.right_onto i
    exact ⟨v, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  have he : (quotient G P.right).inside W = G.inside S := by
    ext e
    simp [quotient, S]
  rw [he, mask_sum, ← sdiff_eq_inter_compl]
  by_cases h0 : 0 ∈ W
  · have hu : U ⊆ S := fun v hv ↦ mem_filter.mpr
      ⟨mem_univ _, ((P.right_zero v).mpr hv).symm ▸ h0⟩
    have hi : G.inside U ⊆ G.inside S := by
      intro e he
      exact Graph.mem_inside.mpr ⟨hu (Graph.mem_inside.mp he).1, hu (Graph.mem_inside.mp he).2⟩
    have hc : (S \ U).card ≤ (W.erase 0).card := by
      apply card_le_card_of_injOn P.right
      · intro v hv
        obtain ⟨hs', hu'⟩ := mem_sdiff.mp hv
        exact mem_erase.mpr ⟨mt (P.right_zero v).mp hu', (mem_filter.mp hs').2⟩
      exact P.right_inj.mono fun v hv ↦ mem_compl.mpr (mem_sdiff.mp hv).2
    have hc' : (S.card:ℝ) + 1 ≤ (W.card:ℝ) + U.card := by
      have := card_sdiff_add_card_eq_card hu
      rw [card_erase_of_mem h0] at hc
      have := card_pos.mpr hW
      exact_mod_cast (show S.card + 1 ≤ W.card + U.card by omega)
    rw [sum_sdiff_eq_sub hi]
    linarith only [hxw S hs, ht.2.2, hc']
  · have hsub : (↑S : Set (Fin n)) ⊆ ↑Uᶜ := by
      intro v hv
      exact mem_compl.mpr fun hu ↦ h0 ((P.right_zero v).mpr hu ▸ (mem_filter.mp hv).2)
    have hc : S.card ≤ W.card := card_le_card_of_injOn P.right
      (fun _ h ↦ (mem_filter.mp h).2) (P.right_inj.mono hsub)
    refine (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun e _ _ ↦ hxn e)).trans ?_
    exact (hxw S hs).trans (by gcongr)

end Split
end ThinTrees.Decomposition
