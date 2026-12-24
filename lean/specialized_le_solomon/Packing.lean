module

public import specialized_le_solomon.Parts

@[expose] public section

/-!
# Disjoint neighborhoods in the path case

Select a heaviest remaining center and remove the centers whose
neighborhoods meet its neighborhood. Each step removes at most nine
centers, including the one selected.
-/
namespace ThinTrees.LS
open Finset
open scoped Classical

theorem charge_neighborhoods {I : Type} (r : Finset I) (N : I → Finset I)
    (hN : ∀ i ∈ r, N i ⊆ r ∧ i ∈ N i ∧ (N i).card ≤ 3)
    (hs : ∀ i ∈ r, ∀ j ∈ N i, i ∈ N j)
    (d : I → ℝ) (hd : ∀ i ∈ r, 0 ≤ d i) (B : ℝ)
    (h : ∀ t ⊆ r, (t : Set I).PairwiseDisjoint N → (∑ i ∈ t, d i) ≤ B) :
    (∑ i ∈ r, d i) ≤ 9*B := by
  suffices aux : ∀ q ⊆ r, ∀ A : ℝ,
      (∀ t ⊆ q, (t : Set I).PairwiseDisjoint N → (∑ i ∈ t, d i) ≤ A) →
      (∑ i ∈ q, d i) ≤ 9*A from aux r (Subset.refl _) B h
  intro q
  induction q using Finset.strongInductionOn with
  | _ q ih =>
    intro hq A ht
    rcases q.eq_empty_or_nonempty with rfl | hn
    · have h₀ := ht ∅ (Subset.refl _) (by simp)
      simpa using mul_nonneg (by norm_num : (0:ℝ) ≤ 9) (show 0 ≤ A by simpa using h₀)
    obtain ⟨i, hi, hmax⟩ := q.exists_max_image d hn
    have hir := hq hi
    let U := q ∩ (N i).biUnion N
    have hU : U ⊆ q := inter_subset_left
    have hiU : i ∈ U := by
      have hii := (hN i hir).2.1
      exact mem_inter.mpr ⟨hi, mem_biUnion.mpr ⟨i, hii, hii⟩⟩
    have hcard : U.card ≤ 9 := by
      calc
        _ ≤ ((N i).biUnion N).card := card_le_card inter_subset_right
        _ ≤ (N i).card * 3 := card_biUnion_le_card_mul _ _ _
          fun j hj => (hN j ((hN i hir).1 hj)).2.2
        _ ≤ 3 * 3 := Nat.mul_le_mul_right 3 (hN i hir).2.2
    have hcost : ∑ k ∈ U, d k ≤ 9 * d i := by
      have h₁ := sum_le_card_nsmul U d (d i) (fun k hk => hmax k (hU hk))
      rw [nsmul_eq_mul] at h₁
      exact h₁.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hd i hir))
    have hrec : (∑ k ∈ q \ U, d k) ≤ 9 * (A - d i) := by
      refine ih _ (sdiff_ssubset hU ⟨i,hiU⟩) (sdiff_subset.trans hq) (A-d i) ?_
      intro t hts hdis
      have hnot : i ∉ t := fun hit => (mem_sdiff.mp (hts hit)).2 hiU
      have hex : (↑(insert i t) : Set I).PairwiseDisjoint N := by
        rw [coe_insert]
        apply hdis.insert
        intro j hj _
        obtain ⟨hjq,hout⟩ := mem_sdiff.mp (hts hj)
        apply Finset.disjoint_left.mpr
        intro k hki hkj
        exact hout (mem_inter.mpr ⟨hjq, mem_biUnion.mpr ⟨k,hki,hs j (hq hjq) k hkj⟩⟩)
      have htot := ht _ (insert_subset hi (hts.trans sdiff_subset)) hex
      rw [sum_insert hnot] at htot
      linarith
    rw [← sum_sdiff hU]
    linarith

end ThinTrees.LS
