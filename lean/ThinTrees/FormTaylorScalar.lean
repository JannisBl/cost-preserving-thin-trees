module

public import Mathlib

@[expose] public section

/-! # Scalar Taylor remainder and the effect of trace normalization -/

noncomputable section
namespace ThinTrees.Form.Taylor

/-- The number of terms is a+1 in the paper. The last condition is the
base-two logarithmic restriction, expressed without evaluating a logarithm. -/
def Sufficient (t ρ : ℝ) (n : ℕ) : Prop :=
  0 < n ∧ 12*t ≤ n ∧ (1/2 : ℝ)^n ≤ ρ/32

theorem exists_terms (t : ℝ) {ρ : ℝ} (hρ : 0 < ρ) : ∃ n, Sufficient t ρ n := by
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ρ/32)
    (by norm_num : (1/2:ℝ) < 1)
  obtain ⟨m,hm⟩ := exists_nat_gt (12*t)
  refine ⟨k+m+1, by omega, ?_, ?_⟩
  · exact hm.le.trans (Nat.cast_le.mpr (by omega))
  exact (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    (show k ≤ k+m+1 by omega)).trans hk.le

theorem least_terms (t : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ n, Sufficient t ρ n ∧ ∀ m, Sufficient t ρ m → n ≤ m := by
  classical
  exact ⟨Nat.find (exists_terms t hρ), Nat.find_spec _, fun _ hm => Nat.find_min' _ hm⟩

def polynomial (n : ℕ) (x : ℝ) := ∑ k ∈ Finset.range n, x^k / k.factorial

private theorem expansion (x : ℝ) (n : ℕ) :
    Real.exp x - polynomial n x = ∑' k : ℕ, x^(k+n) / (k+n).factorial := by
  have h := NormedSpace.expSeries_div_hasSum_exp x
  rw [Real.exp_eq_exp_ℝ, ← h.tsum_eq, ← h.summable.sum_add_tsum_nat_add n, polynomial]
  exact add_sub_cancel_left _ _

theorem positive {n : ℕ} {x : ℝ} (hn : 0 < n) (hx : 0 ≤ x) : 0 < polynomial n x := by
  unfold polynomial
  apply Finset.sum_pos'
  · intro i _
    positivity
  exact ⟨0, Finset.mem_range.mpr hn, by simp⟩

theorem below {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : polynomial n x ≤ Real.exp x := by
  rw [← sub_nonneg, expansion]
  exact tsum_nonneg fun _ => by positivity

/-- Bound the Taylor tail term by term after scaling x to n. This gives
the standard (e x / n)^n bound even before division by exp x. -/
theorem remainder {x : ℝ} {n : ℕ} (hn : 0 < n) (hx : 0 ≤ x) (hu : x ≤ n) :
    Real.exp x - polynomial n x ≤ (Real.exp 1 * x / n)^n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let c := x / n
  have hc : 0 ≤ c := by unfold c; positivity
  have hc' : c ≤ 1 := (div_le_one hn').mpr hu
  let f (y : ℝ) (k : ℕ) := y^(k+n)/(k+n).factorial
  have hs (y : ℝ) : Summable (f y) := (summable_nat_add_iff n).mpr
    (NormedSpace.expSeries_div_hasSum_exp y).summable
  have hle (k : ℕ) : f x k ≤ c^n * f n k := by
    unfold f
    calc
      _ = c^(k+n) * ((n:ℝ)^(k+n)/(k+n).factorial) := by
        rw [← mul_div_assoc, ← mul_pow, show c * n = x from div_mul_cancel₀ _ hn'.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hc hc' (by omega)) (by positivity)
  calc
    _ = ∑' k, f x k := expansion x n
    _ ≤ ∑' k, c^n * f n k := (hs x).tsum_le_tsum hle ((hs n).mul_left _)
    _ = c^n * (Real.exp n - polynomial n n) := by rw [tsum_mul_left, expansion]
    _ ≤ c^n * Real.exp n :=
      mul_le_mul_of_nonneg_left (sub_le_self _ (positive hn hn'.le).le) (by positivity)
    _ = _ := by
      rw [show Real.exp n = Real.exp 1 ^ n from by simp,
        ← mul_pow, mul_comm c, ← mul_div_assoc]

theorem error {x t ρ : ℝ} {n : ℕ} (hs : Sufficient t ρ n) (hx : 0 ≤ x) (hu : x ≤ 2*t) :
    Real.exp x - polynomial n x ≤ (ρ/32) * Real.exp x := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast hs.1
  have hratio : Real.exp 1 * x / n ≤ 1/2 := by
    rw [div_le_iff₀ hn]
    nlinarith only [mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le hx, hs.2.1, hu]
  have he : 1 ≤ Real.exp x := Real.one_le_exp_iff.mpr hx
  exact (remainder hs.1 hx (by linarith only [hs.2.1, hu, hx])).trans
    ((pow_le_pow_left₀ (by positivity) hratio _).trans
      (hs.2.2.trans (le_mul_of_one_le_right ((by positivity : 0 ≤ (1/2:ℝ)^n).trans hs.2.2) he)))

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- For simultaneous diagonalizations this is exactly the trace norm of
the difference of the normalized matrices. No dimension factor is lost. -/
theorem normalized_error {x y : ι → ℝ} {δ : ℝ} (hx : ∀ i, 0 < x i)
    (hy : ∀ i, x i ≤ y i) (he : ∀ i, y i - x i ≤ δ * y i) :
    ∑ i, |x i / (∑ j, x j) - y i / (∑ j, y j)| ≤ 2*δ := by
  let X := ∑ i, x i
  let Y := ∑ i, y i
  have hp : 0 < X := Finset.sum_pos (fun i _ => hx i) Finset.univ_nonempty
  have hxy : X ≤ Y := Finset.sum_le_sum (fun i _ => hy i)
  have hq := hp.trans_le hxy
  have ht : Y - X ≤ δ*Y := by
    unfold X Y
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ => he i
  calc
    _ ≤ ∑ i, (x i / X - x i / Y + (y i / Y - x i / Y)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      apply (abs_sub_le (x i / X) (x i / Y) (y i / Y)).trans
      have h1 := div_le_div_of_nonneg_left (hx i).le hp hxy
      have h2 := div_le_div_of_nonneg_right (hy i) hq.le
      rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_sub_comm (x i / Y),
        abs_of_nonneg (sub_nonneg.mpr h2)]
    _ = 2 * ((Y-X)/Y) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_div]
      change X/X - X/Y + (Y/Y - X/Y) = _
      rw [div_self hp.ne', div_self hq.ne']
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_iff₀ hq).mpr ht) (by norm_num)

end ThinTrees.Form.Taylor
