module

public import Mathlib

@[expose] public section

namespace ThinTrees

/-- The consecutive pair of the tight chain at which the first odd
entries appear. We choose just the two adjacent members needed in the
proof, by minimizing the upper member and maximizing the lower one. -/
theorem odd_block {m : ℕ} (F : Set (Finset (Fin m))) (O : Finset (Fin m))
    (hne : O.Nonempty) (h0 : ∅ ∈ F) (hi : ∀ A ∈ F, ∀ B ∈ F, A ∩ B ∈ F)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hp : ∀ A ∈ F, Even (O ∩ A).card) :
    (∃ e ∈ O, ∀ A ∈ F, e ∉ A) ∨
      (∃ e ∈ O, ∃ f ∈ O, e ≠ f ∧ ∀ A ∈ F, (e ∈ A ↔ f ∈ A)) := by
  classical
  let C := Finset.univ.filter (fun A : Finset (Fin m) => A ∈ F ∧ (O ∩ A).Nonempty)
  by_cases hC : C.Nonempty
  · right
    obtain ⟨A, hA, hmin⟩ := Finset.exists_min_image C Finset.card hC
    obtain ⟨hAF, hmeet⟩ := (Finset.mem_filter.mp hA).2
    let D := Finset.univ.filter (fun B : Finset (Fin m) => B ∈ F ∧ B ⊂ A)
    have hneD : D.Nonempty :=
      ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0,
        Finset.empty_ssubset.mpr (hmeet.mono Finset.inter_subset_right)⟩⟩
    obtain ⟨B, hB, hmax⟩ := Finset.exists_max_image D Finset.card hneD
    obtain ⟨hBF, hBA⟩ := (Finset.mem_filter.mp hB).2
    have outside (e : Fin m) (he : e ∈ O) : e ∉ B := by
      intro heb
      have hbc : B ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBF,
        e, Finset.mem_inter.mpr ⟨he, heb⟩⟩
      exact (Finset.card_lt_card hBA).not_ge (hmin B hbc)
    have htwo : 1 < (O ∩ A).card := by
      have hpos := Finset.card_pos.mpr hmeet
      obtain ⟨k, hk⟩ := hp A hAF
      omega
    obtain ⟨e, he, f, hf, hef⟩ := Finset.one_lt_card.mp htwo
    refine ⟨e, (Finset.mem_inter.mp he).1, f, (Finset.mem_inter.mp hf).1, hef, ?_⟩
    intro S hS
    let U := B ∪ (A ∩ S)
    have hUF : U ∈ F := hu _ hBF _ (hi _ hAF _ hS)
    have hUA : U ⊆ A := Finset.union_subset hBA.1 Finset.inter_subset_left
    have block (x y : Fin m) (hx : x ∈ O ∩ A) (hy : y ∈ O ∩ A) (hxs : x ∈ S) : y ∈ S := by
      have hxu : x ∈ U := Finset.mem_union.mpr (.inr
        (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).2,hxs⟩))
      have hbu : B ⊂ U := ⟨Finset.subset_union_left,
        fun h => outside x (Finset.mem_inter.mp hx).1 (h hxu)⟩
      have hau : A ⊆ U := by
        by_contra h
        exact (Finset.card_lt_card hbu).not_ge (hmax U
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUF, hUA, h⟩))
      have hyu := hau (Finset.mem_inter.mp hy).2
      exact (Finset.mem_inter.mp ((Finset.mem_union.mp hyu).resolve_left
        (outside y (Finset.mem_inter.mp hy).1))).2
    exact ⟨block e f he hf, block f e hf he⟩
  · obtain ⟨e, he⟩ := hne
    refine Or.inl ⟨e, he, ?_⟩
    intro A hA heA
    exact hC ⟨A, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hA, e, Finset.mem_inter.mpr ⟨he, heA⟩⟩⟩

end ThinTrees
