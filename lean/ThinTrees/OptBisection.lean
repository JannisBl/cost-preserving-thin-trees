module

public import Mathlib

@[expose] public section

/-! # Rational bisection with the two unequal tolerances from Lemma 3.6 -/

namespace ThinTrees.Optimization

/-- A yes answer is a lower bound with error ν/16. A no answer is an upper
bound with error ν/8. Both answers may be valid for the same threshold. -/
def Threshold (v : ℝ) (ν : ℚ) (test : ℚ → Bool) : Prop :=
  ∀ b, if test b then (b : ℝ) - ν / 16 ≤ v else v ≤ (b : ℝ) + ν / 8

def step (test : ℚ → Bool) (ν : ℚ) (I : ℚ × ℚ) : ℚ × ℚ :=
  if I.2 - I.1 ≤ ν then I else
    let b := (I.1 + I.2)/2
    if test b then (b - ν/16, I.2) else (I.1, b + ν/8)

def rounds (M ν : ℚ) : ℕ := 3 * (Nat.log2 ⌈2*M/ν⌉₊ + 1)

/-- Executable with any deterministic threshold oracle. -/
def bisect (test : ℚ → Bool) (M ν : ℚ) : ℚ :=
  let I := (step test ν)^[rounds M ν] (-M, M)
  (I.1 + I.2)/2

variable {v : ℝ} {M ν : ℚ} {test : ℚ → Bool}

private def Encloses (I : ℚ × ℚ) (v : ℝ) : Prop := (I.1 : ℝ) ≤ v ∧ v ≤ I.2

private theorem enclosure (h : Threshold v ν test) {I : ℚ × ℚ} (hi : Encloses I v) :
    Encloses (step test ν I) v := by
  unfold step
  split
  · exact hi
  have ht := h ((I.1 + I.2)/2)
  dsimp
  split <;> rename_i he <;> simp only [he, ↓reduceIte] at ht
  · exact ⟨by simpa using ht,hi.2⟩
  · exact ⟨hi.1,by simpa using ht⟩

private theorem shrink (hν : 0 < ν) (I : ℚ × ℚ) :
    (step test ν I).2 - (step test ν I).1 ≤ max ν (3/4 * (I.2 - I.1)) := by
  unfold step
  split
  · exact le_max_of_le_left ‹_›
  apply le_max_of_le_right
  dsimp
  split <;> dsimp <;> linarith

private theorem invariant (h : Threshold v ν test) (hm : |v| ≤ (M : ℝ)) (hν : 0 < ν) (n : ℕ) :
    let I := (step test ν)^[n] (-M, M)
    Encloses I v ∧ I.2 - I.1 ≤ max ν ((3/4)^n * (2*M)) := by
  induction n with
  | zero =>
    constructor
    · simpa [Encloses] using abs_le.mp hm
    · simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]
      apply le_max_of_le_right
      linarith
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨enclosure h ih.1, (shrink hν _).trans ?_⟩
    apply max_le (le_max_left _ _)
    apply (mul_le_mul_of_nonneg_left ih.2 (by norm_num : (0 : ℚ) ≤ 3/4)).trans
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℚ) ≤ 3/4)]
    apply max_le
    · exact le_max_of_le_left (by linarith)
    · exact le_max_of_le_right (by rw [pow_succ]; exact le_of_eq (by ring))

private theorem rounds_suffice (hm : 0 ≤ M) (hν : 0 < ν) : (3/4)^rounds M ν * (2*M) ≤ ν := by
  let n := Nat.log2 ⌈2*M/ν⌉₊ + 1
  have hn : 2*M/ν ≤ (2:ℚ)^n := by
    apply (Nat.le_ceil _).trans
    exact_mod_cast Nat.lt_log2_self.le
  rw [rounds, pow_mul]
  apply (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num) (show (3/4 : ℚ)^3 ≤ 1/2 by norm_num) n)
    (show 0 ≤ 2 * M by positivity)).trans
  rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  exact (div_le_iff₀ hν).mp hn |>.trans_eq (mul_comm _ _)

theorem bisect_correct (h : Threshold v ν test) (hm : |v| ≤ (M : ℝ)) (hν : 0 < ν) :
    |(bisect test M ν : ℝ) - v| ≤ ν := by
  have hm₀ : 0 ≤ M := by exact_mod_cast (abs_nonneg _).trans hm
  let I := (step test ν)^[rounds M ν] (-M, M)
  obtain ⟨⟨hl,hu⟩,hi⟩ := invariant h hm hν (rounds M ν)
  rw [max_eq_left (rounds_suffice hm₀ hν)] at hi
  have hw : (I.2 : ℝ) - I.1 ≤ (ν:ℝ) := by exact_mod_cast hi
  change (I.1 : ℝ) ≤ v at hl
  change v ≤ (I.2 : ℝ) at hu
  change |(((I.1 + I.2)/2 : ℚ) : ℝ) - v| ≤ ν
  push_cast
  rw [abs_le]
  constructor <;> linarith

end ThinTrees.Optimization
