module

public import ThinTrees.Moves

@[expose] public section
/-! # Conditional expectations with inexact objective values (§3.3)

A branch is selected by comparing estimates, with ties going to the
first branch. The loss of 2δ is charged once for each decision, including
a decision that fixes two symbols. -/

noncomputable section
namespace ThinTrees

variable {m : ℕ}

abbrev Score (m : ℕ) := Finset (Fin m) → Finset (Fin m) → ℝ

def CanChoose (O : Finset (Fin m)) (V : Score m) : Prop :=
  ∀ U R, U ⊆ O → R ⊆ O → Disjoint U R →
    (∀ e ∈ U, 2 * V U R ≤ V (U.erase e) R + V (U.erase e) (insert e R)) ∧
    (∀ e ∈ U, ∀ f ∈ U, e ≠ f →
      2 * V U R ≤ V ((U.erase e).erase f) (insert e R) +
        V ((U.erase e).erase f) (insert f R))

def Accurate (O : Finset (Fin m)) (V est : Score m) (δ : ℝ) : Prop :=
  ∀ U R, U ⊆ O → R ⊆ O → Disjoint U R → |est U R - V U R| ≤ δ

private theorem better_leaf (O : Finset (Fin m)) (ok : Finset (Fin m) → Prop)
    (V est : Score m) {δ : ℝ} (hd : 0 ≤ δ) (ha : Accurate O V est δ)
    {U R A B W : Finset (Fin m)} (hw : W ⊆ O) (hh : W.card < U.card)
    (hA : A ⊆ O) (hB : B ⊆ O) (hda : Disjoint W A) (hdb : Disjoint W B)
    (h : 2 * V U R ≤ V W A + V W B)
    (left : ∃ T, T ⊆ O ∧ ok T ∧ V W A ≤ V ∅ T + 2 * δ * W.card)
    (right : ∃ T, T ⊆ O ∧ ok T ∧ V W B ≤ V ∅ T + 2 * δ * W.card) :
    ∃ T, T ⊆ O ∧ ok T ∧ V U R ≤ V ∅ T + 2 * δ * U.card := by
  obtain ⟨la,ua⟩ := abs_le.mp (ha W A hw hA hda)
  obtain ⟨lb,ub⟩ := abs_le.mp (ha W B hw hB hdb)
  have hc : (W.card : ℝ) + 1 ≤ U.card := by exact_mod_cast hh
  have hc' := mul_le_mul_of_nonneg_left hc hd
  by_cases he : est W B ≤ est W A
  · obtain ⟨T, ht, hok, hv⟩ := left
    exact ⟨T, ht, hok, by linarith only [hv,h,ua,lb,he,hc',hd]⟩
  · obtain ⟨T, ht, hok, hv⟩ := right
    exact ⟨T, ht, hok, by linarith only [hv,h,ub,la,lt_of_not_ge he,hc',hd]⟩

theorem choose_from (O : Finset (Fin m)) (ok : Finset (Fin m) → Prop)
    (V est : Score m) {δ : ℝ} (hd : 0 ≤ δ) (ha : Accurate O V est δ) (hV : CanChoose O V)
    {U R : Finset (Fin m)} (hm : Moves ok U R) :
    U ⊆ O → R ⊆ O → Disjoint U R →
      ∃ T, T ⊆ O ∧ ok T ∧ V U R ≤ V ∅ T + 2 * δ * U.card := by
  induction hm with
  | done hok =>
    intro _ hR _
    exact ⟨_, hR, hok, by simp⟩
  | @single U R e he _ _ ih₀ ih₁ =>
    intro hU hR hdis
    have hs := (Finset.erase_subset e U).trans hU
    have hd₀ := Finset.disjoint_of_subset_left (Finset.erase_subset e U) hdis
    have hd₁ := Finset.disjoint_insert_right.mpr ⟨Finset.notMem_erase e U, hd₀⟩
    have h₁ := Finset.insert_subset (hU he) hR
    exact better_leaf O ok V est hd ha hs (Finset.card_erase_lt_of_mem he)
      hR h₁ hd₀ hd₁ ((hV U R hU hR hdis).1 e he) (ih₀ hs hR hd₀) (ih₁ hs h₁ hd₁)
  | @pair U R e f he hf hne _ _ ih₁ ih₂ =>
    intro hU hR hdis
    have hsub := (Finset.erase_subset f (U.erase e)).trans (Finset.erase_subset e U)
    have hs := hsub.trans hU
    have hd' := Finset.disjoint_of_subset_left hsub hdis
    have he' : e ∉ (U.erase e).erase f :=
      fun h => Finset.notMem_erase e U (Finset.mem_of_mem_erase h)
    have hd₁ := Finset.disjoint_insert_right.mpr ⟨he', hd'⟩
    have hd₂ := Finset.disjoint_insert_right.mpr ⟨Finset.notMem_erase f (U.erase e), hd'⟩
    have h₁ := Finset.insert_subset (hU he) hR
    have h₂ := Finset.insert_subset (hU hf) hR
    have hc := lt_of_le_of_lt (Finset.card_le_card (Finset.erase_subset f (U.erase e)))
      (Finset.card_erase_lt_of_mem he)
    exact better_leaf O ok V est hd ha hs hc h₁ h₂ hd₁ hd₂
      ((hV U R hU hR hdis).2 e he f hf hne) (ih₁ hs h₁ hd₁) (ih₂ hs h₂ hd₂)

def potential (p : EdgeVec m) (P ε : ℝ) (V : Score m) : Score m :=
  fun U R => ε * ((∑ i ∈ R, p i) + (∑ i ∈ U, p i) / 2) - P * V U R

theorem potential_midpoint (O : Finset (Fin m)) (p : EdgeVec m) {P ε : ℝ} (hp : 0 ≤ P)
    {V : Score m} (h : CanChoose O (-V)) : CanChoose O (potential p P ε V) := by
  intro U R hU hR hd
  obtain ⟨hs,hpair⟩ := h U R hU hR hd
  simp only [Pi.neg_apply] at hs hpair
  constructor
  · intro e he
    have heR := Finset.disjoint_left.mp hd he
    have ha := Finset.add_sum_erase U p he
    simp only [potential, Finset.sum_insert heR]
    linarith only [mul_le_mul_of_nonneg_left (hs e he) hp, congrArg (ε * ·) ha]
  · intro e he f hf hef
    have heR := Finset.disjoint_left.mp hd he
    have hfR := Finset.disjoint_left.mp hd hf
    have ha := Finset.add_sum_erase U p he
    have hb := Finset.add_sum_erase (U.erase e) p (Finset.mem_erase.mpr ⟨hef.symm, hf⟩)
    simp only [potential, Finset.sum_insert heR, Finset.sum_insert hfR]
    linarith only [mul_le_mul_of_nonneg_left (hpair e he f hf hef) hp,
      congrArg (ε * ·) ha, congrArg (ε * ·) hb]

end ThinTrees
