module

public import ThinTrees.ProductSplit

@[expose] public section

/-!
# Combining independent choices of quotient trees

A set W meeting U uses at most |W ∩ U|−1 inside edges in expectation
and has at most |W ∖ U|+1 vertices after contraction. Applying both
rank inequalities proves feasibility, also along the prolongation of
any chord in the product.
-/

noncomputable section
namespace ThinTrees.Decomposition
open Finset Filter Topology

variable {n m : ℕ} {G : Graph n m} {x : EdgeVec m} {U : Finset (Fin n)}
  (P : Split U)

lemma Split.combine (desc : SpanningPolytopeDescription) (hn : 0 < n) (hu : 0 < U.card)
    {z w : EdgeVec m} (hz : z ∈ (quotient G P.left).poly)
    (hw : w ∈ (quotient G P.right).poly) (hs : ∀ e, e ∉ G.inside U → z e = 0) :
    z + w ∈ G.poly := by
  obtain ⟨hzn,hzt,hzw⟩ := (desc _ hu _).mp hz
  obtain ⟨hwn,hwt,hww⟩ := (desc _ (by omega) _).mp hw
  refine (desc _ hn _).mpr ⟨fun e ↦ add_nonneg (hzn e) (hwn e), ?_, ?_⟩
  · have hc : (Uᶜ.card:ℝ) + U.card = n := by exact_mod_cast
      (show Uᶜ.card + U.card = n by simp)
    simp only [Pi.add_apply, sum_add_distrib, hzt, hwt, Nat.cast_add, Nat.cast_one]
    linarith
  intro W hW
  simp only [Pi.add_apply, sum_add_distrib]
  have hr : ∑ e ∈ G.inside W, w e ≤ ((W.image P.right).card:ℝ) - 1 := by
    refine le_trans ?_ (hww _ (hW.image P.right))
    refine sum_le_sum_of_subset_of_nonneg ?_ fun e _ _ ↦ hwn e
    intro e he
    obtain ⟨h1,h2⟩ := Graph.mem_inside.mp he
    exact Graph.mem_inside.mpr ⟨mem_image_of_mem P.right h1,mem_image_of_mem P.right h2⟩
  by_cases h0 : (W ∩ U).Nonempty
  · have hL : ∑ e ∈ G.inside W, z e ≤ ((W ∩ U).card:ℝ) - 1 := by
      have he : ∑ e ∈ G.inside W, z e = ∑ e ∈ G.inside (W ∩ U), z e := by
        symm
        apply sum_subset
        · intro e he
          obtain ⟨h1,h2⟩ := Graph.mem_inside.mp he
          exact Graph.mem_inside.mpr ⟨(mem_inter.mp h1).1,(mem_inter.mp h2).1⟩
        · intro e he hn'
          refine hs e fun h ↦ hn' ?_
          obtain ⟨h1,h2⟩ := Graph.mem_inside.mp he
          obtain ⟨h3,h4⟩ := Graph.mem_inside.mp h
          exact Graph.mem_inside.mpr ⟨mem_inter.mpr ⟨h1,h3⟩,mem_inter.mpr ⟨h2,h4⟩⟩
      rw [he]
      refine le_trans ?_ ((hzw _ (h0.image P.left)).trans (by gcongr; exact card_image_le))
      refine sum_le_sum_of_subset_of_nonneg ?_ fun e _ _ ↦ hzn e
      intro e he
      obtain ⟨h1,h2⟩ := Graph.mem_inside.mp he
      exact Graph.mem_inside.mpr ⟨mem_image_of_mem P.left h1,mem_image_of_mem P.left h2⟩
    have hc : (W.image P.right).card + (W ∩ U).card ≤ W.card + 1 := by
      have hs' : W.image P.right ⊆ insert 0 ((W \ U).image P.right) := by
        intro i hi
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
        by_cases hv' : v ∈ U
        · exact mem_insert.mpr (.inl ((P.right_zero v).mpr hv'))
        exact mem_insert.mpr (.inr (mem_image_of_mem P.right (mem_sdiff.mpr ⟨hv,hv'⟩)))
      have hc' := (card_le_card hs').trans (card_insert_le 0 _)
      have him : ((W \ U).image P.right).card ≤ (W \ U).card := card_image_le
      have := card_inter_add_card_sdiff W U
      omega
    have hc' : ((W.image P.right).card:ℝ) + (W ∩ U).card ≤ W.card + (1:ℝ) :=
      by exact_mod_cast hc
    linarith
  · have he : ∑ e ∈ G.inside W, z e = 0 := sum_eq_zero fun e he ↦
      hs e fun he' ↦ h0 ⟨G.src e, mem_inter.mpr
        ⟨(Graph.mem_inside.mp he).1,(Graph.mem_inside.mp he').1⟩⟩
    rw [he, zero_add]
    exact hr.trans (by gcongr; exact card_image_le)

/-- An interior extension in each child gives one in the parent using
the same parameter t. All zero entries stay zero. -/
lemma Split.glue (desc : SpanningPolytopeDescription) (hn : 0 < n) (hu : 0 < U.card)
    {A B : Finset (Fin m)}
    (ha : Extends (quotient G P.left) (mask (G.inside U) x) (incidence A))
    (hb : Extends (quotient G P.right) (mask (G.inside U)ᶜ x) (incidence B))
    (hsa : A ⊆ G.inside U) (hsb : B ⊆ (G.inside U)ᶜ) :
    Extends G x (incidence (A ∪ B)) := by
  have he : incidence (A ∪ B) = incidence A + incidence B := by
    ext e
    by_cases h : e ∈ A
    · have h' : e ∉ B := fun he' ↦ (mem_compl.mp (hsb he')) (hsa h)
      simp [incidence, h, h']
    simp [incidence, h]
  have hsup (e) (h : e ∉ G.inside U) : incidence A e = 0 :=
    ite_eq_right (mt (@hsa e) h)
  rw [he]
  refine ⟨P.combine desc hn hu ha.1 hb.1 hsup, (ha.2.and hb.2).mono ?_⟩
  intro t ht
  have hh : prolong x (incidence A + incidence B) t =
      prolong (mask (G.inside U) x) (incidence A) t +
      prolong (mask (G.inside U)ᶜ x) (incidence B) t := by
    unfold prolong
    conv_lhs => rw [← mask_add (G.inside U) x]
    rw [add_sub_add_comm, smul_add]
    abel
  rw [hh]
  exact P.combine desc hn hu ht.1 ht.2 (fun e h ↦ by simp [prolong, mask, h, hsup e h])

end ThinTrees.Decomposition
