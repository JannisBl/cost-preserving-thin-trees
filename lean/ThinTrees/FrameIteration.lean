module

public import ThinTrees.FramePotential

@[expose] public section

/-!
# Rational rescaling loop from Lemma 2.2

The determinant lemma lets us test the prescribed leverage threshold using
just two rational determinants. We always choose the first violating edge.
The potential argument bounds the fuel and the exponent on each weight.
-/

noncomputable section
namespace ThinTrees.Frame
open Matrix Finset

variable {n m b : ℕ} {G : Graph (n + 1) m}

abbrev Weights (m : ℕ) := Fin m → ℚ
def lift (q : Weights m) : EdgeVec m := fun e ↦ q e
def cQ (b : ℕ) : ℚ := 1 / (4 * (b:ℚ)^2)
def change (b : ℕ) (q : Weights m) (e : Fin m) : Weights m :=
  Function.update q e ((1 - cQ b) * q e)
def detQ (G : Graph (n+1) m) (q : Weights m) : ℚ :=
  (∑ e, q e • vecMulVec (edge G ℚ e) (edge G ℚ e)).det
def bad (G : Graph (n+1) m) (b : ℕ) (q : Weights m) : Finset (Fin m) :=
  univ.filter fun e ↦ detQ G (change b q e) <
    detQ G q * (1 - cQ b * ((1 + 1 / (b:ℚ)) / b))

def run (G : Graph (n+1) m) (b : ℕ) : ℕ → Weights m → Weights m
  | 0, q => q
  | k+1, q =>
    if h : (bad G b q).Nonempty then
      run G b k (change b q ((bad G b q).min' h))
    else q

lemma lift_det (G : Graph (n+1) m) (q : Weights m) :
    (detQ G q : ℝ) = (S G (lift q)).det := by
  have hu (a : Fin (n+1)) (i : Fin n) : (unitAt ℚ a i : ℝ) = unitAt ℝ a i := by
    cases a using Fin.cases <;> simp [unitAt, Pi.single_apply, apply_ite]
  rw [detQ, Rat.cast_det]
  congr 1
  ext i j
  simp only [S, form, map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply,
    Rat.cast_sum, Rat.cast_mul, lift, edge, Pi.sub_apply, Rat.cast_sub, hu]

lemma lift_change (q : Weights m) (e : Fin m) :
    lift (change b q e) = rescale b (lift q) e := by
  funext f
  by_cases he : f = e
  · subst f; simp [lift, change, rescale, stepSize, cQ]
  simp [lift, change, rescale, he]

variable {q : Weights m}

lemma bad_iff (h : Packed G b) (hb : 1 ≤ b) (hq : ∀ e, 0 < lift q e) (e : Fin m) :
    e ∈ bad G b q ↔ threshold b < leverage G (lift q) e := by
  have hd := (positive h hb hq).det_pos
  have hc := (step_bounds hb).1
  rw [bad, mem_filter_univ, ← Rat.cast_lt (K := ℝ), lift_det,
    lift_change, det_change h hb hq, Rat.cast_mul, lift_det, mul_lt_mul_iff_right₀ hd]
  simp only [cQ, Rat.cast_sub, Rat.cast_mul, Rat.cast_one, Rat.cast_div, Rat.cast_pow,
    Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_add]
  rw [sub_lt_sub_iff_left]
  exact mul_lt_mul_iff_right₀ hc

private lemma done_of_no_bad (h : Packed G b) (hb : 1 ≤ b) (hq : ∀ e, 0 < lift q e)
    (he : ¬(bad G b q).Nonempty) : ∀ e, leverage G (lift q) e ≤ threshold b :=
  fun e ↦ le_of_not_gt fun h' ↦ he ⟨e, (bad_iff h hb hq e).mpr h'⟩

lemma run_correct (h : Packed G b) (hb : 1 ≤ b) (k : ℕ) (hq : ∀ e, 0 < lift q e)
    (hΦ : potential G b (lift q) ≤ k * (1 / (8 * (b:ℝ)^4))) :
    (∀ e, 0 < lift (run G b k q) e) ∧
      (∀ e, leverage G (lift (run G b k q)) e ≤ threshold b) ∧
      (∀ e, ∃ j ≤ k, run G b k q e = (1 - cQ b)^j * q e) := by
  induction k generalizing q with
  | zero =>
    simp only [run]
    have he : ¬ (bad G b q).Nonempty := by
      rintro ⟨e, he⟩
      have hd := decrease h hb hq ((bad_iff h hb hq e).mp he)
      have hn := potential_nonneg h hb (rescale_positive hb hq e)
      have hbp : (0:ℝ) < b := by exact_mod_cast (show 0 < b from hb)
      have hp : 0 < 1 / (8 * (b:ℝ)^4) := by positivity
      rw [Nat.cast_zero, zero_mul] at hΦ
      linarith
    exact ⟨hq, done_of_no_bad h hb hq he, fun e ↦ ⟨0, le_rfl, by simp⟩⟩
  | succ k ih =>
    rw [run]
    split
    next he =>
      let e := (bad G b q).min' he
      have hb' := (bad_iff h hb hq e).mp (min'_mem _ _)
      have hp : ∀ f, 0 < lift (change b q e) f := by
        rw [lift_change]
        exact rescale_positive hb hq e
      have hΦ' : potential G b (lift (change b q e)) ≤ k * (1 / (8 * (b:ℝ)^4)) := by
        rw [lift_change]
        rw [Nat.cast_succ] at hΦ
        linarith only [hΦ, decrease h hb hq hb']
      obtain ⟨h1, h2, h3⟩ := ih hp hΦ'
      refine ⟨h1, h2, fun f ↦ ?_⟩
      obtain ⟨j, hj, heq⟩ := h3 f
      by_cases hf : f = e
      · subst f
        exact ⟨j+1, Nat.succ_le_succ hj, by
          rw [heq, change, Function.update_self, pow_succ, mul_assoc]⟩
      exact ⟨j, Nat.le_succ_of_le hj, by rw [heq, change, Function.update_of_ne hf]⟩
    next he =>
      exact ⟨hq, done_of_no_bad h hb hq he, fun e ↦ ⟨0, Nat.zero_le _, by simp⟩⟩

def weights (G : Graph (n+1) m) (b : ℕ) : Weights m := run G b (8 * b^4 * m) 1

/-- Starting with all ones, 8b⁴m updates suffice. Each final weight has
a rational representation whose numerator and denominator are powers of
integers at most 4b² with exponents bounded by the number of updates. -/
theorem weights_spec (h : Packed G b) (hb : 1 ≤ b) :
    (∀ e, 0 < lift (weights G b) e) ∧
      (∀ e, leverage G (lift (weights G b)) e ≤ threshold b) ∧
      (∀ e, ∃ j ≤ 8 * b^4 * m, weights G b e =
        (4 * (b:ℚ)^2 - 1)^j / (4 * (b:ℚ)^2)^j) := by
  have hbp : (0:ℝ) < b := by exact_mod_cast (show 0 < b from hb)
  have hp : potential G b (lift 1) ≤ ((8 * b^4 * m : ℕ):ℝ) * (1 / (8 * (b:ℝ)^4)) := by
    rw [show lift (1 : Weights m) = 1 by ext; simp [lift]]
    refine (potential_initial h hb).trans (le_of_eq ?_)
    push_cast
    field_simp
  obtain ⟨h1, h2, h3⟩ := run_correct h hb _ (by simp [lift]) hp
  refine ⟨h1, h2, fun e ↦ ?_⟩
  obtain ⟨j, hj, he⟩ := h3 e
  refine ⟨j, hj, ?_⟩
  have hbq : (0:ℚ) < b := by exact_mod_cast (show 0 < b from hb)
  rw [weights, he, Pi.one_apply, mul_one, ← div_pow]
  congr 1
  unfold cQ
  field_simp

end ThinTrees.Frame
