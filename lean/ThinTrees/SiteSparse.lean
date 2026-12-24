module

public import ThinTrees.SiteForests

@[expose] public section

/-! # Induced-edge bound for the retained forests -/

noncomputable section
namespace ThinTrees
open Finset UnionRank

variable {n m t : ℕ} {H : Graph (n+1) m} {S : Finset (Fin m)} {q : ℝ}

theorem Graph.inside_rank (hb : H.trees.Nonempty) (Y : Finset (Fin (n+1))) :
    baseRank H.trees (H.inside Y) ≤ Y.card - 1 := by
  obtain ⟨T,ht,he⟩ := baseRank_attained hb (H.inside Y)
  rw [← he]
  rcases Y.eq_empty_or_nonempty with h|h
  · have hi : H.inside Y = ∅ := by ext; simp [h]
    simp [hi]
  have hh := Graph.poly_rank (by omega) (H.tree_mem_poly ht) Y h
  rw [incidence_sum,← Nat.cast_one (R := ℝ), ← Nat.cast_sub (card_pos.mpr h)] at hh
  exact_mod_cast hh

/-- Prune to a maximum union of ⌈q⌉ forests. When the requested
strength is nonpositive no edge is needed. -/
theorem Graph.StrongOn.sparse (hs : H.StrongOn S q) (hq : q ≤ t) :
    ∃ A ⊆ S, H.StrongOn A q ∧ ∀ Y, (H.inside Y ∩ A).card ≤ t * (Y.card - 1) := by
  by_cases hp : 0 < q
  · obtain ⟨A,ha,hf,hs',_⟩ := hs.maximum_forests hp
    refine ⟨A,ha,hs',fun Y ↦ ?_⟩
    rw [inter_comm]
    exact (hf.rank _).trans (Nat.mul_le_mul (Nat.ceil_le.mpr hq)
      (Graph.inside_rank (hs.trees_nonempty hp) Y))
  exact ⟨∅,empty_subset _,fun k _ _ ↦
    (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hp) (Nat.cast_nonneg k)).trans
      (Nat.cast_nonneg _),by simp⟩

end ThinTrees
