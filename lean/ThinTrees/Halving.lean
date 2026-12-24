module

public import ThinTrees.Deletion

@[expose] public section

/-! # Lemma 3.1 from the three estimates in Section 3

The sign choices are adaptive. For the potential calculation multiply the
normalized potential by ε p(O). This avoids dividing by a small total prize.
The deletion cost is expressed in the original units. -/

noncomputable section
namespace ThinTrees

variable {m : ℕ}

def HalfCuts (l : List (Ends m)) (O J : Finset (Fin m)) (ε C : ℝ) : Prop :=
  ∀ s : Ends m → Bool,
    (1-ε) * (∑ i ∈ Separated s, incidence J i) ≤
      (1/2+ε) * (∑ i ∈ Separated s, incidence O i) + C * changes s l

/-- The combinatorial guarantees of Lemma 3.1 for a given Λ and Λ₀.
The condition on the prize is the only one involving the cutoff. -/
def HalvingAt (Λ Λ₀ : ℕ) : Prop :=
  ∀ {m : ℕ} (O : Finset (Fin m)), O.Nonempty →
  ∀ (l : List (Ends m)), ListsPairs O l →
  ∀ (p : EdgeVec m), (∀ i, 0 ≤ p i) → (∀ i ∈ O, 0 < p i) →
  ∀ ε : ℝ, 0 < ε → ε ≤ 1/16 →
  ∀ ok : Finset (Fin m) → Prop, Moves ok O ∅ →
    ∃ R J, R ⊆ O ∧ ok R ∧ J ⊆ R ∧
      (Λ₀ ≤ Λ → (1/2-ε) * cost p (incidence O) ≤ cost p (incidence J)) ∧
      HalfCuts l O J ε (Λ / ε^20)

def Halving : Prop := ∃ Λ₀ : ℕ, 1 ≤ Λ₀ ∧ ∀ Λ : ℕ, 1 ≤ Λ → HalvingAt Λ Λ₀

/-- Interface to the relaxation. The terminal inequality combines the
complete-assignment comparison with the feasible additive SDP guarantee.
These hypotheses must hold for one and the same function V. -/
structure Estimates (O : Finset (Fin m)) (l : List (Ends m)) (p : EdgeVec m)
    (ε : ℝ) (Λ Λ₀ : ℕ) (V est : Score m) : Prop where
  midpoint : CanChoose O (-V)
  initial : Λ₀ ≤ Λ → V O ∅ ≤ ε^2 / 4
  precision : Accurate O V est (ε^2 / (16 * O.card))
  terminal : ∀ R ⊆ O, ∃ d, DeletionFeasible O R l ε (Λ / ε^20) d ∧
    cost p d ≤ cost p (incidence O) * (V ∅ R + ε^2 / 4)

theorem half_of_estimates {Λ Λ₀ : ℕ}
    (h : ∀ {m : ℕ} (O : Finset (Fin m)), O.Nonempty →
      ∀ l, ListsPairs O l → ∀ p : EdgeVec m, (∀ i, 0 ≤ p i) → (∀ i ∈ O, 0 < p i) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1/16 → ∃ V est, Estimates O l p ε Λ Λ₀ V est) :
    HalvingAt Λ Λ₀ := by
  intro m O hO l hl p hp hpo ε he hu ok hm
  obtain ⟨V, est, hv⟩ := h O hO l hl p hp hpo ε he hu
  let P := cost p (incidence O)
  have hp0 : 0 ≤ P := by
    unfold P
    rw [cost_incidence]
    exact Finset.sum_nonneg fun i _ => hp i
  let ν := ε^2 / (16 * O.card)
  have hc : (0 : ℝ) < O.card := by exact_mod_cast Finset.card_pos.mpr hO
  have hν : 0 ≤ ν := by unfold ν; positivity
  have ha : Accurate O (potential p P ε V) (potential p P ε est) (P*ν) := by
    intro U R hU hR hd
    have hdiff := hv.precision U R hU hR hd
    unfold potential
    rw [show ∀ x y z : ℝ, (x-P*y)-(x-P*z) = -(P*(y-z)) by intros; ring,
      abs_neg, abs_mul, abs_of_nonneg hp0]
    exact mul_le_mul_of_nonneg_left hdiff hp0
  obtain ⟨R,hr,hok,hscore⟩ := choose_from O ok _ _ (mul_nonneg hp0 hν) ha
    (potential_midpoint O p hp0 hv.midpoint) hm (Finset.Subset.refl O)
      (Finset.empty_subset _) (by simp)
  obtain ⟨d, hfeas, hcost⟩ := hv.terminal R hr
  obtain ⟨J,hJ,hpaid,hkeep⟩ := threshold_delete R p d hp hfeas.1 hfeas.2.1 ε
  refine ⟨R,J,hr,hok,hJ,?_,fun s => (hkeep _).trans (hfeas.cuts s)⟩
  intro hΛ
  have herror : 2 * (P * ν) * O.card = P * ε^2 / 8 := by
    unfold ν
    field_simp
    ring
  rw [herror] at hscore
  simp only [potential, Finset.sum_empty, zero_add, zero_div, add_zero,
    ← cost_incidence] at hscore
  have hinit := mul_le_mul_of_nonneg_left (hv.initial hΛ) hp0
  change (1/2-ε)*P ≤ _
  apply (mul_le_mul_iff_right₀ he).mp
  change ε * (P / 2) - P * V O ∅ ≤
    ε * cost p (incidence R) - P * V ∅ R + P * ε^2 / 8 at hscore
  change _ ≤ P * _ at hcost
  linarith only [hpaid,hscore,hcost,hinit,mul_nonneg hp0 (sq_nonneg ε)]

end ThinTrees
