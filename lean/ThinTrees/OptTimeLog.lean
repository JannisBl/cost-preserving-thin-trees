module

public import ThinTrees.OptTimeArithmetic
public import ThinTrees.LogSeries

@[expose] public section

/-! # Polynomial bounds for the logarithm in the entropy oracle

The binary exponent and the series length are obtained by comparisons
against a linear range of powers of two. The rational expression for the
logarithm uses the same precision rule on every invocation.
-/

namespace ThinTrees.Optimization
open Finset

variable {b c : ℕ} {q h : ℚ}

theorem log_abs_le (hq : 0 < q) (hb : Bits b q) : (Int.log 2 q).natAbs ≤ b := by
  have hu : (2:ℚ)^Int.log 2 q ≤ (2:ℚ)^(b:ℤ) := by
    rw [zpow_natCast]
    exact (by simpa using Int.zpow_log_le_self (by decide : 1 < 2) hq :
      (2:ℚ)^Int.log 2 q ≤ q).trans ((le_abs_self _).trans hb.abs_le)
  have hl : (2:ℚ)^(-(b:ℤ)) < (2:ℚ)^(Int.log 2 q + 1) := by
    rw [zpow_neg,zpow_natCast]
    have h1 : q⁻¹ ≤ 2^b := (le_abs_self _).trans hb.inv.abs_le
    have h2 : ((2:ℚ)^b)⁻¹ ≤ q := by simpa using one_div_le_one_div_of_le (inv_pos.mpr hq) h1
    exact h2.trans_lt (by simpa using Int.lt_zpow_succ_log_self (by decide : 1 < 2) q)
  rw [zpow_le_zpow_iff_right₀ (by norm_num)] at hu
  rw [zpow_lt_zpow_iff_right₀ (by norm_num)] at hl
  omega

def maxTerms (b c : ℕ) := 6 + b + c

theorem terms_le {k : ℤ} (hk : k.natAbs ≤ b) (hh : 0 < h) (hc : Bits c h) :
    terms k h ≤ maxTerms b c := by
  rw [terms,Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  apply Nat.ceil_le.mpr
  push_cast
  have h₁ : |(k:ℚ)| + 1 ≤ 2^b := by
    rw [← Int.cast_abs,← Int.natCast_natAbs]
    exact_mod_cast (Nat.succ_le_of_lt (hk.trans_lt Nat.lt_two_pow_self))
  have h₂ : h⁻¹ ≤ 2^c := (le_abs_self _).trans hc.inv.abs_le
  rw [div_eq_mul_inv,maxTerms,pow_add,pow_add]
  apply mul_le_mul _ h₂ (inv_nonneg.mpr hh.le) (by positivity)
  norm_num
  linarith

variable {I : ℚ → Prop}

theorem Work.zpow_two {k : ℤ} (hk : k.natAbs ≤ b) : Work I (5+b*4) ((2:ℚ)^k) := by
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast,zpow_natCast]
    change n ≤ b at hk
    exact (Work.two.pow n).mono (by omega)
  | negSucc n =>
    rw [Int.negSucc_eq, zpow_neg,← Nat.cast_add_one,zpow_natCast,← one_div]
    exact (Work.one.div (Work.two.pow (n+1))).mono (by omega)

def seriesWork (a n : ℕ) :=
  3 + (1 + n * (2 + (2*n+1)*(2*(a+3)+2) + (2*n+2) + 1 + 1)) + 1

theorem series_work {y : ℚ} {a n N : ℕ} (hy : Work I a y) (hn : n ≤ N) :
    Work I (seriesWork a N) (series y n) := by
  have hr : Work I (2*(a+3)+1) ((y-1)/(y+1)) :=
    ((hy.sub Work.one).div (hy.add Work.one)).mono (by omega)
  have ht (j : ℕ) (hj : j ∈ range n) :
      Work I (2+(2*N+1)*(2*(a+3)+2)+(2*N+2)+1)
        (((y-1)/(y+1))^(2*j+1)/(2*j+1:ℚ)) := by
    have hz : Work I (2*N+2) (2*j+1:ℚ) := by
      have := mem_range.mp hj
      simpa using (Work.nat (I := I) (2*j+1)).mono (b := 2*N+2) (by omega)
    have hp : Work I (2+(2*N+1)*(2*(a+3)+2)) (((y-1)/(y+1))^(2*j+1)) := by
      apply (hr.pow _).mono
      have := mem_range.mp hj
      gcongr
      omega
    exact hp.div hz
  apply (Work.two.mul (Work.sum (range n) _ ht)).mono
  rw [card_range]
  unfold seriesWork
  gcongr

def logWork (b c : ℕ) :=
  let N := maxTerms b c
  (b+1 + seriesWork 3 N + 1) + seriesWork (b+1 + (5+b*4) + 1) N + 1

theorem log_work (hq : 0 < q) (hb : Bits b q) (hh : 0 < h) (hc : Bits c h)
    (hi : I q) : Work I (logWork b c) (approxLog q h) := by
  let k := Int.log 2 q
  have hk := log_abs_le hq hb
  have ht := terms_le hk hh hc
  have h1 : Work I (b+1) (k:ℚ) := (Work.lit _).mono (Nat.succ_le_succ hk)
  have h2 := (Work.read hi hb).div (Work.zpow_two hk)
  exact (h1.mul (series_work Work.two ht)).add (series_work h2 ht)

end ThinTrees.Optimization
