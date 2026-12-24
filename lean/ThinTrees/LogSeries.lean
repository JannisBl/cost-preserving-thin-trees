module

public import Mathlib

@[expose] public section

/-! # Deterministic rational logarithms for weak separation, Lemma 3.6

The only inputs to the approximation are a positive rational and the
desired step h. All terms are evaluated in ℚ. The truncation length uses
an integer base-two logarithm, including for a determinant below one.
-/

namespace ThinTrees.Optimization
open Finset

def series (y : ℚ) (n : ℕ) : ℚ :=
  2 * ∑ j ∈ range n, ((y-1)/(y+1)) ^ (2*j+1) / (2*j+1 : ℚ)

def terms (k : ℤ) (h : ℚ) : ℕ :=
  Nat.clog 2 ⌈64 * (|(k : ℚ)| + 1) / h⌉₊

def approxLog (q h : ℚ) : ℚ :=
  let k := Int.log 2 q
  let N := terms k h
  k * series 2 N + series (q / 2^k) N

theorem series_bound (y : ℚ) (hl : 1 ≤ y) (hu : y ≤ 2) (n : ℕ) :
    |Real.log y - (series y n : ℝ)| ≤ 1 / 2^n := by
  have hl' : 1 ≤ (y:ℝ) := by exact_mod_cast hl
  have hu' : (y:ℝ) ≤ 2 := by exact_mod_cast hu
  let x := ((y:ℝ) - 1) / (y+1)
  have hp : 0 < (y:ℝ) + 1 := by linarith
  have hx : 0 ≤ x := div_nonneg (by linarith) hp.le
  have hx' : x ≤ 1/3 := (div_le_iff₀ hp).mpr (by linarith)
  have he : (1+x)/(1-x) = (y:ℝ) := by
    rw [div_eq_iff (show 1-x ≠ 0 by linarith)]
    unfold x
    field_simp
    ring
  have hs := Real.sum_range_sub_log_div_le (x := x) (by rw [abs_of_nonneg hx]; linarith) n
  rw [he,abs_of_nonneg hx] at hs
  have hc : 1 - x^2 ≥ 2/3 := by nlinarith
  have hpow : x^(2*n+1) ≤ (1/2)^n * (1/3) := by
    rw [pow_succ,pow_mul]
    exact mul_le_mul (pow_le_pow_left₀ (sq_nonneg x) (by nlinarith) n) hx' hx (by positivity)
  have htail : x^(2*n+1) / (1-x^2) ≤ 1 / 2^n / 2 := by
    apply (div_le_iff₀ (by linarith : 0 < 1-x^2)).mpr
    rw [one_div_pow] at hpow
    refine hpow.trans ?_
    linarith only [mul_le_mul_of_nonneg_left hc (show (0:ℝ) ≤ 1 / 2^n by positivity)]
  let L := ∑ i ∈ range n, x^(2*i+1)/(2*i+1 : ℝ)
  have hz : |(1:ℝ)/2 * Real.log y - L| ≤ 1 / 2^n / 2 := hs.trans htail
  have hcast : (series y n : ℝ) = 2 * L := by
    simp [series,L,x]
  rw [hcast,abs_le]
  constructor <;> linarith only [(abs_le.mp hz).1,(abs_le.mp hz).2]

theorem terms_bound (k : ℤ) {h : ℚ} (hh : 0 < h) :
    (|(k:ℝ)|+1) * (1 / 2^terms k h) ≤ (h:ℝ)/64 := by
  have hle : 64 * (|(k : ℚ)| + 1) / h ≤ 2^terms k h :=
    (Nat.le_ceil _).trans (by
      have hn : ⌈64 * (|(k : ℚ)| + 1) / h⌉₊ ≤ 2^terms k h := Nat.le_pow_clog (by decide) _
      exact_mod_cast hn)
  have hl : 64 * (|(k:ℝ)| + 1) / h ≤ 2^terms k h := by exact_mod_cast hle
  rw [← mul_div_assoc, mul_one,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [(div_le_iff₀ (show 0 < (h:ℝ) by exact_mod_cast hh)).mp hl]

theorem approxLog_error {q h : ℚ} (hq : 0 < q) (hh : 0 < h) :
    |Real.log q - (approxLog q h : ℝ)| ≤ (h:ℝ)/64 := by
  let k := Int.log 2 q
  let N := terms k h
  let y := q / 2^k
  have hl : 1 ≤ y := (one_le_div (by positivity)).mpr
    (by simpa [k] using Int.zpow_log_le_self (by decide : 1 < 2) hq)
  have hu : y ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by
    have h₀ := Int.lt_zpow_succ_log_self (by decide : 1 < 2) q
    simpa [k,zpow_add₀,mul_comm] using h₀.le)
  have hcast : (approxLog q h : ℝ) = k * (series 2 N : ℝ) + (series y N : ℝ) := by
    simp only [approxLog,N,k,y,Rat.cast_add,Rat.cast_mul,Rat.cast_intCast]
  have logy : Real.log y = Real.log q - (k:ℝ) * Real.log 2 := by
    rw [show (y:ℝ) = (q:ℝ) / 2^k by simp [y], Real.log_div (by positivity) (by positivity),
      Real.log_zpow]
  have h2 : |Real.log 2 - (series 2 N : ℝ)| ≤ 1 / 2^N := by
    simpa using series_bound 2 (by norm_num) le_rfl N
  rw [hcast, show Real.log q - (k * (series 2 N : ℝ) + (series y N : ℝ)) =
    (k:ℝ) * (Real.log 2 - (series 2 N : ℝ)) + (Real.log y - (series y N : ℝ)) by
      rw [logy]; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)) (series_bound y hl hu N))
  simpa [add_mul,N] using terms_bound k hh

end ThinTrees.Optimization
