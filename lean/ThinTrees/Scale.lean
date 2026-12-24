module

public import Mathlib

@[expose] public section

/-! # Uniform estimates for the dyadic prize rounding (§3.4)
Index i = j - 1 runs from 0 to h - 1. -/

noncomputable section
namespace ThinTrees

def eps (η : ℝ) (i : ℕ) := η / (16 * ((i : ℝ)+1)^2)
def losses (η : ℝ) (h : ℕ) := ∑ i ∈ Finset.range h, eps η i
def moment (j : ℕ) := (j : ℝ)^40 * (1/2 : ℝ)^j
def charge (η : ℝ) (Λ : ℕ) (i : ℕ) := 2 * (Λ / eps η i ^ 20) / 2^i
def charges (η : ℝ) (Λ h : ℕ) := ∑ i ∈ Finset.range h, charge η Λ i
def momentBound := 4 * (16 : ℝ)^20 * ∑' j : ℕ, moment j

variable {η : ℝ}

theorem eps_pos (h : 0 < η) (i : ℕ) : 0 < eps η i := by unfold eps; positivity

theorem eps_small (h : η < 1) (i : ℕ) : eps η i ≤ 1/16 := by
  rw [eps, div_le_iff₀ (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℝ) i]

theorem loss_bound (h : 0 < η) (j : ℕ) : losses η j ≤ η/8 := by
  -- A telescoping upper bound of two for the sum of reciprocal squares.
  suffices losses η j + η / (8 * ((j : ℝ)+1)) ≤ η / 8 by
    exact le_trans (le_add_of_nonneg_right (by positivity)) this
  induction j with
  | zero =>
    simp [losses]
  | succ j ih =>
    rw [losses, Finset.sum_range_succ, ← losses, Nat.cast_succ]
    have hstep : eps η j + η / (8 * ((j : ℝ)+1+1)) ≤ η / (8 * ((j : ℝ)+1)) := by
      unfold eps
      field_simp
      nlinarith [Nat.cast_nonneg (α := ℝ) j]
    linarith

theorem moment_summable : Summable moment :=
  summable_pow_mul_geometric_of_norm_lt_one 40 (by norm_num)

theorem moment_nonneg (j : ℕ) : 0 ≤ moment j := by unfold moment; positivity

theorem momentBound_nonneg : 0 ≤ momentBound :=
  mul_nonneg (by norm_num) (tsum_nonneg moment_nonneg)

theorem charge_nonneg (h : 0 < η) (Λ i : ℕ) : 0 ≤ charge η Λ i := by
  have := eps_pos h i
  unfold charge
  positivity

theorem charges_nonneg (h : 0 < η) (Λ j : ℕ) : 0 ≤ charges η Λ j :=
  Finset.sum_nonneg fun i _ => charge_nonneg h Λ i

theorem charges_bound (h : 0 < η) (Λ j : ℕ) :
    charges η Λ j ≤ momentBound * Λ / η^20 := by
  let K := 4 * (16 : ℝ)^20 * Λ / η^20
  have he (i : ℕ) : charge η Λ i = K * moment (i+1) := by
    unfold charge K moment eps
    rw [Nat.cast_succ, one_div, inv_pow, pow_succ (2 : ℝ) i]
    field_simp
    ring
  have hh := moment_summable.sum_le_tsum (Finset.range (j+1)) (fun i _ => moment_nonneg i)
  rw [Finset.sum_range_succ', show moment 0 = 0 by norm_num [moment], add_zero] at hh
  unfold charges
  simp_rw [he]
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hh (show 0 ≤ K by unfold K; positivity)).trans ?_
  exact le_of_eq (by unfold K momentBound; ring)

theorem inflate_step (η : ℝ) (i : ℕ) :
    Real.exp (4 * losses η i) * (1 + 4 * eps η i) ≤ Real.exp (4 * losses η (i+1)) := by
  rw [losses, losses, Finset.sum_range_succ, mul_add 4, Real.exp_add]
  gcongr
  simpa only [add_comm] using Real.add_one_le_exp (4 * eps η i)

end ThinTrees
