module

public import ThinTrees.SiteSparse

@[expose] public section

/-! # The refinement inequality and the choice of the inner component -/

noncomputable section
namespace ThinTrees.Site
open Finset

variable {n m t : ℕ} {P : Site n m} {q τ : ℝ} {U W : Finset (Fin (P.rank+1))}

private lemma count_inside (hs : P.Strength q) (ht : P.Test t τ U W) :
    q * U.card ≤ ((P.H.inside Wᶜ).card : ℝ) + (P.between U W).card := by
  have hu : Uᶜ.Nonempty := by
    obtain ⟨v,hv⟩ := card_pos.mp (ht.pos.trans ht.le)
    exact ⟨v,mem_compl.mpr fun h ↦ disjoint_left.mp ht.apart h hv⟩
  obtain ⟨D⟩ := Decomposition.split_exists hu
  have ha : P.H.crossing D.right ⊆ P.H.inside Wᶜ ∪ P.between U W := by
    intro e he
    have hb : P.H.src e ∈ U ∨ P.H.dst e ∈ U := by
      by_contra! h
      exact Graph.mem_crossing.mp he (((D.right_zero _).mpr (mem_compl.mpr h.1)).trans
        ((D.right_zero _).mpr (mem_compl.mpr h.2)).symm)
    simp [between]
    rcases hb with h|h
    · have := disjoint_left.mp ht.apart h
      tauto
    · have := disjoint_left.mp ht.apart h
      tauto
  have h := hs _ _ D.right_onto
  conv_lhs at h => rw [compl_compl]
  exact h.trans (by exact_mod_cast (card_le_card ha).trans (card_union_le _ _))

lemma test_density (hs : P.Strength q) (ht : P.Test t τ U W)
    (hl : τ < q) (hu : q ≤ t) (hn : 0 ≤ τ) (hm : τ ≤ t/4) :
    2 ≤ Wᶜ.card ∧ 10 * (Wᶜ.card-1) ≤ 7 * P.rank ∧ Wᶜ.card-1 ≤ 2 * U.card ∧
    (q - splitLoss τ U.card) * ((Wᶜ.card : ℝ) - 1) ≤ ((P.H.inside Wᶜ).card : ℝ) := by
  let a : ℝ := ⌈(U.card : ℝ)^(1/4:ℝ)⌉₊
  let d := (U ∪ W)ᶜ.card - 1
  have hs' : 1 ≤ (U.card:ℝ) := by exact_mod_cast ht.pos
  have ha : 1 ≤ a := (Real.one_le_rpow hs' (by norm_num : (0:ℝ) ≤ 1/4)).trans (Nat.le_ceil _)
  have hb : ((P.between U W).card:ℝ) + (t:ℝ) * d < τ * U.card / a := ht.bound
  have hb' := hb.trans_le (div_le_self (by positivity) ha)
  have hi := count_inside hs ht
  have hd : 2 ≤ Wᶜ.card := by
    by_contra! h
    have h0 : P.H.inside Wᶜ = ∅ := by
      simpa using Graph.inside_small (S := univ) (H := P.H) (fun e _ ↦ P.proper e)
        (show Wᶜ.card ≤ 1 by omega)
    rw [h0, card_empty, Nat.cast_zero] at hi
    nlinarith only [hi,hb',mul_nonneg (Nat.cast_nonneg (α:=ℝ) t) (Nat.cast_nonneg (α:=ℝ) d),
      mul_lt_mul_of_pos_right hl (by linarith : 0 < (U.card:ℝ))]
  have h1 : Wᶜ.card = U.card + (U ∪ W)ᶜ.card := by
    have h := card_le_univ (U ∪ W)
    rw [card_union_of_disjoint ht.apart] at h
    rw [card_compl,card_compl,card_union_of_disjoint ht.apart]
    omega
  have h2 : Wᶜ.card - 1 ≤ U.card + d := by unfold d; omega
  have h3 : 2 * d ≤ U.card := by
    have hh : 2 * (d:ℝ) ≤ U.card := by
      have hh' := mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α:=ℝ) U.card)
      have hp := Nat.cast_nonneg (α:=ℝ) (P.between U W).card
      have ht' : 0 < (t:ℝ) := by linarith
      apply le_of_mul_le_mul_left _ ht'
      nlinarith only [hb',hh',hp,mul_nonneg ht'.le (Nat.cast_nonneg (α:=ℝ) d)]
    exact_mod_cast hh
  have h4 := ht.le
  have h5 : W.card + Wᶜ.card = P.rank+1 := by simp
  refine ⟨hd, by omega, by omega, ?_⟩
  have hh : (Wᶜ.card : ℝ) - 1 ≤ U.card + (d:ℝ) := by
    have : (Wᶜ.card : ℝ) ≤ U.card + (d:ℝ) + 1 := by exact_mod_cast
      (show Wᶜ.card ≤ U.card + d + 1 by omega)
    linarith
  have hh' : (U.card : ℝ) ≤ 2 * ((Wᶜ.card:ℝ) - 1) := by
    have : (U.card:ℝ) + 2 ≤ 2 * (Wᶜ.card:ℝ) := by exact_mod_cast
      (show U.card + 2 ≤ 2 * Wᶜ.card by omega)
    linarith
  have hx : τ * U.card / a ≤ splitLoss τ U.card * ((Wᶜ.card:ℝ) - 1) := by
    change _ ≤ 2*τ / a * _
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by linarith)
    nlinarith only [mul_le_mul_of_nonneg_left hh' hn]
  linarith only [hx,hb,hi,mul_le_mul_of_nonneg_left hh (hn.trans hl.le),
    mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) d)]

lemma Test.choose (hs : P.Strength q) (ht : P.Test t τ U W)
    (hl : τ < q) (hu : q ≤ t) (hn : 0 ≤ τ) (hm : τ ≤ t/4) :
    ∃ Y : Finset (Fin (P.rank+1)), 2 ≤ Y.card ∧ Y.card ≤ P.rank ∧
      Y.card-1 ≤ 2*U.card ∧ 10*(Y.card-1) ≤ 7*P.rank ∧
      (q - splitLoss τ U.card) * ((Y.card : ℝ) - 1) ≤ ((P.H.inside Y).card : ℝ) ∧
      ∀ Z : Finset (Fin (P.rank+1)), Z ⊂ Y → Z.Nonempty →
        ((P.H.inside Z).card:ℝ) ≤ (q - splitLoss τ U.card) * ((Z.card:ℝ) - 1) := by
  obtain ⟨ha,hb,hc,hd⟩ := test_density hs ht hl hu hn hm
  let F := Wᶜ.powerset.filter fun Y ↦ 2 ≤ Y.card ∧
    (q - splitLoss τ U.card) * ((Y.card:ℝ) - 1) ≤ ((P.H.inside Y).card:ℝ)
  obtain ⟨Y,hy,hmin⟩ := exists_min_image F card
    ⟨Wᶜ,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),ha,hd⟩⟩
  obtain ⟨hy,hy1,hy2⟩ := mem_filter.mp hy
  have hsub := mem_powerset.mp hy
  have := card_le_card hsub
  refine ⟨Y,hy1,by omega,by omega,by omega,hy2,fun Z hz hz' ↦ ?_⟩
  by_cases h : 2 ≤ Z.card
  · exact le_of_not_gt fun h' ↦ (card_lt_card hz).not_ge
      (hmin Z (mem_filter.mpr ⟨mem_powerset.mpr (hz.1.trans hsub),h,h'.le⟩))
  have h1 : Z.card = 1 := by have := card_pos.mpr hz'; omega
  have h2 : P.H.inside Z = ∅ := by
    simpa using Graph.inside_small (S := univ) (H := P.H) (fun e _ ↦ P.proper e) h1.le
  simp [h1,h2]

end ThinTrees.Site
