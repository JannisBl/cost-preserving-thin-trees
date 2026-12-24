module

public import ThinTrees.MoveSign
public import ThinTrees.Halving

@[expose] public section

/-! # Using the adaptive move algorithm in one halving step -/

namespace ThinTrees.MoveSearch

variable {m k q : ℕ} {B : Set (Subsets m)} {O : Subsets m} {a : Fin m → ℕ}
  {oracle : Subsets m → Bool} {minimize : MinPlan m}

/-- The scaled potential is compared over the rationals. -/
def estimated (p : Fin m → ℚ) (ε : ℚ) (O : Subsets m) (est : Estimate m) : Estimate m :=
  fun U R => ε * ((∑ i ∈ R, p i) + (∑ i ∈ U, p i) / 2) - (∑ i ∈ O, p i) * est U R

theorem estimated_cast (p : Fin m → ℚ) (ε : ℚ) (O : Subsets m) (est : Estimate m)
    (U R : Subsets m) :
    (estimated p ε O est U R : ℝ) =
      potential (fun i => p i) (cost (fun i => p i) (incidence O)) ε
        (fun U R => (est U R : ℝ)) U R := by
  unfold estimated potential
  rw [cost_incidence]
  push_cast
  rfl

/-- The signs selected using the rank queries and the estimated potential
give the prize and cut conclusions on the very same path of moves. -/
theorem half_with (h : Correct B oracle) (hb : B.Nonempty) (hex : HasExchange B)
    (hm : Minimizes minimize q (2*k*m)) (hO : O.Nonempty)
    (hf : fits B (2*k) (counts a ∅ O)) {p : Fin m → ℚ}
    (hp : ∀ i, 0 ≤ (p i : ℝ)) {ε : ℚ} (he : (0:ℝ) < ε)
    {Λ Λ₀ : ℕ} {l : List (Ends m)} {V : Score m} {est : Estimate m}
    (hv : Estimates O l (fun i => (p i : ℝ)) ε Λ Λ₀ V (fun U R => (est U R : ℝ)))
    (result : Subsets m → Subsets m → Prop)
    (hfinish : ∀ R ⊆ O, ∃ J ⊆ R, result R J ∧ HalfCuts l O J ε (Λ/(ε:ℝ)^20) ∧
      (ε:ℝ) * (cost (fun i => p i) (incidence R) - cost (fun i => p i) (incidence J)) ≤
      cost (fun i => p i) (incidence O) * (V ∅ R + (ε:ℝ)^2/4)) :
    let run := sign minimize k a (estimated p ε O est) O.card O ∅
    let R := run.run oracle
    run.cost oracle ≤ 2*O.card^3*(q+1)*m ∧ R ⊆ O ∧ afterRounding B k a R ∧
    ∃ J ⊆ R, result R J ∧ (Λ₀ ≤ Λ → (1/2-(ε:ℝ)) * cost (fun i => p i) (incidence O) ≤
      cost (fun i => p i) (incidence J)) ∧ HalfCuts l O J ε (Λ / (ε:ℝ)^20) := by
  let P := cost (fun i => (p i : ℝ)) (incidence O)
  have hp0 : 0 ≤ P := by
    unfold P
    rw [cost_incidence]
    exact Finset.sum_nonneg (fun i _ => hp i)
  let ν := (ε:ℝ)^2 / (16 * O.card)
  have hc : (0 : ℝ) < O.card := by exact_mod_cast Finset.card_pos.mpr hO
  have hν : 0 ≤ ν := by unfold ν; positivity
  have ha : Accurate O (potential (fun i => p i) P ε V)
      (fun U R => (estimated p ε O est U R : ℝ)) (P*ν) := by
    intro U R hU hR hd
    have hdiff := hv.precision U R hU hR hd
    dsimp only
    rw [estimated_cast]
    unfold potential
    change |(_ - P * (est U R : ℝ)) - (_ - P * V U R)| ≤ _
    rw [show ∀ x y z : ℝ, (x-P*y)-(x-P*z) = -(P*(y-z)) by intros; ring,
      abs_neg, abs_mul, abs_of_nonneg hp0]
    exact mul_le_mul_of_nonneg_left hdiff hp0
  intro run R
  obtain ⟨hr,hok,hscore,hcount⟩ := sign_odd ha
    (potential_midpoint O (fun i => p i) hp0 hv.midpoint) h hb hex hm (mul_nonneg hp0 hν) hf
  change R ⊆ O at hr
  change potential (fun i => p i) P ε V O ∅ ≤ potential (fun i => p i) P ε V ∅ R +
    2*(P*ν)*O.card at hscore
  obtain ⟨J,hJ,hresult,hcuts,hpaid⟩ := hfinish R hr
  refine ⟨hcount,hr,hok,J,hJ,hresult,?_,hcuts⟩
  intro hΛ
  have herror : 2 * (P * ν) * O.card = P * (ε:ℝ)^2 / 8 := by
    unfold ν
    field_simp
    ring
  rw [herror] at hscore
  simp only [potential, Finset.sum_empty, zero_add, zero_div, add_zero,
    ← cost_incidence] at hscore
  have hinit := mul_le_mul_of_nonneg_left (hv.initial hΛ) hp0
  change (1/2-(ε:ℝ))*P ≤ _
  apply (mul_le_mul_iff_right₀ he).mp
  change (ε:ℝ) * (P / 2) - P * V O ∅ ≤
    (ε:ℝ) * cost (fun i => p i) (incidence R) - P * V ∅ R + P * (ε:ℝ)^2 / 8 at hscore
  change _ ≤ P * _ at hpaid
  linarith only [hpaid,hscore,hinit,mul_nonneg hp0 (sq_nonneg (ε:ℝ))]

/-- Threshold the rational coordinates of the actual deletion solver. -/
def keep (R : Subsets m) (d : Fin m → ℚ) (ε : ℚ) := R.filter fun i => d i < ε

theorem finish {p d : Fin m → ℚ} {ε : ℚ} {l : List (Ends m)} {C : ℝ}
    (hp : ∀ i, 0 ≤ (p i : ℝ)) (hd : DeletionFeasible O R l ε C (fun i => d i)) :
    keep R d ε ⊆ R ∧ HalfCuts l O (keep R d ε) ε C ∧
    (ε:ℝ) * (cost (fun i => p i) (incidence R) - cost (fun i => p i) (incidence (keep R d ε))) ≤
      cost (fun i => p i) (fun i => d i) := by
  let J := keep R d ε
  have h (i : Fin m) : (ε:ℝ)*(incidence R i - incidence J i) ≤ d i ∧
      (1-(ε:ℝ))*incidence J i ≤ incidence R i - d i := by
    by_cases hj : i ∈ J
    · have ht := Finset.mem_filter.mp hj
      have he := (Rat.cast_lt (K := ℝ)).mpr ht.2
      rw [show incidence R i = 1 by simp [incidence,ht.1],
        show incidence J i = 1 by simp [incidence,hj]]
      exact ⟨by simpa using hd.1 i, by linarith⟩
    rw [show incidence J i = 0 by simp [incidence,hj], sub_zero, mul_zero]
    refine ⟨?_,sub_nonneg.mpr (hd.2.1 i)⟩
    by_cases hr : i ∈ R
    · have hle := le_of_not_gt (fun hh => hj (Finset.mem_filter.mpr ⟨hr,hh⟩))
      simpa [incidence,hr] using (Rat.cast_le (K := ℝ)).mpr hle
    simpa [incidence,hr] using hd.1 i
  refine ⟨Finset.filter_subset _ _,fun s => le_trans ?_ (hd.cuts s),?_⟩
  · rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ => (h i).2
  · unfold cost
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_sub, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h i).1 (hp i)

end ThinTrees.MoveSearch
