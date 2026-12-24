module

public import Mathlib

@[expose] public section

/-! # Spectral lower bound and telescoping the response potential -/

noncomputable section
namespace ThinTrees.Form

open Matrix NormedSpace
open scoped Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def potential (H : Matrix ι ι ℝ) := Real.log (exp H).trace

theorem exp_conjugate (U : unitary (Matrix ι ι ℝ)) (X : Matrix ι ι ℝ) :
    exp (Unitary.conjStarAlgAut ℝ _ U X) = Unitary.conjStarAlgAut ℝ _ U (exp X) := by
  exact (NormedSpace.map_exp (Unitary.conjStarAlgAut ℝ _ U) (by
    change Continuous (fun x => (U : Matrix ι ι ℝ) * x * star (U : Matrix ι ι ℝ))
    fun_prop) X).symm

theorem trace_conjugate (U : unitary (Matrix ι ι ℝ)) (X : Matrix ι ι ℝ) :
    (Unitary.conjStarAlgAut ℝ _ U X).trace = X.trace := by
  rw [Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul]

theorem trace_exp {H : Matrix ι ι ℝ} (hH : H.IsHermitian) :
    (exp H).trace = ∑ i, Real.exp (hH.eigenvalues i) := by
  conv_lhs =>
    rw [hH.spectral_theorem, exp_conjugate, trace_conjugate, Matrix.exp_diagonal,
      Matrix.trace_diagonal]
  simp [Real.exp_eq_exp_ℝ]

theorem trace_exp_pos [Nonempty ι] {H : Matrix ι ι ℝ} (hH : H.IsHermitian) :
    0 < (exp H).trace := by
  rw [trace_exp hH]
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

/-- The largest eigenvalue is bounded by log tr exp, so every eigenvalue
of the slack is nonnegative. -/
theorem potential_spectral {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    {b : ℝ} (hb : potential H ≤ b) : (b • (1 : Matrix ι ι ℝ) - H).PosSemidef := by
  have he (i : ι) : hH.eigenvalues i ≤ b := by
    apply le_trans _ hb
    unfold potential
    rw [trace_exp hH]
    exact (Real.log_exp _).symm.le.trans (Real.log_le_log (Real.exp_pos _)
      (Finset.single_le_sum (fun i _ => (Real.exp_pos _).le) (Finset.mem_univ i)))
  let U := Unitary.conjStarAlgAut ℝ _ hH.eigenvectorUnitary
  have hu : H = U (diagonal hH.eigenvalues) := by
    simpa [U] using hH.spectral_theorem
  have hpos : (b • (1 : Matrix ι ι ℝ) - diagonal hH.eigenvalues).PosSemidef := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_sub,
      Matrix.posSemidef_diagonal_iff]
    simpa using he
  rw [hu, ← map_one U, ← map_smul, ← map_sub]
  unfold U
  rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
  exact hpos.mul_mul_conjTranspose_same _

/-- State just before round j. The first state is zero. -/
def state (M : ℕ → Matrix ι ι ℝ) (η R : ℝ) (j : ℕ) :=
  -(η/R) • (∑ i ∈ Finset.range j, M i)

omit [Fintype ι] [DecidableEq ι] in
theorem state_next (M : ℕ → Matrix ι ι ℝ) (η R : ℝ) (j : ℕ) :
    state M η R (j+1) = state M η R j - η • (R⁻¹ • M j) := by
  rw [state, state, Finset.sum_range_succ, smul_add, neg_smul, neg_smul, smul_smul,
    div_eq_mul_inv, sub_eq_add_neg]

variable [Nonempty ι]

/-- Telescoping with the paper's parameters yields a half-μ margin for
the average response. -/
theorem telescoping {M : ℕ → Matrix ι ι ℝ} {T : ℕ} {ρ R : ℝ} (hρ : 0 < ρ)
    (hR : 0 < R) (ht : 16 * (Fintype.card ι : ℝ) ≤ T * ρ^2)
    (hs : (state M (ρ/4) R T).IsHermitian)
    (hstep : ∀ j < T, potential (state M (ρ/4) R (j+1)) ≤
      potential (state M (ρ/4) R j) - 15 * (ρ/4) * ρ / 16 + (ρ/4)^2 / 2) :
    ((∑ j ∈ Finset.range T, M j) - ((ρ*R)*T/2) • (1 : Matrix ι ι ℝ)).PosSemidef := by
  let g := fun j => potential (state M (ρ/4) R j)
  have hsum : (∑ j ∈ Finset.range T, (g (j+1) - g j)) ≤
      ∑ _j ∈ Finset.range T, (-15 * (ρ/4) * ρ / 16 + (ρ/4)^2 / 2) := by
    refine Finset.sum_le_sum fun j hj => ?_
    unfold g
    linarith only [hstep j (Finset.mem_range.mp hj)]
  rw [Finset.sum_range_sub, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have h0 : g 0 ≤ Fintype.card ι := by
    simp only [g, state, Finset.range_zero, Finset.sum_empty, smul_zero, potential,
      exp_zero, Matrix.trace_one]
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < Fintype.card ι)
    linarith
  have hg : g T ≤ - (ρ/4) * ρ * T / 2 := by
    linarith only [h0, hsum, ht, show 0 ≤ (T:ℝ)*ρ^2 by positivity]
  have h := potential_spectral hs hg
  have hmul := h.smul (by positivity : 0 ≤ R / (ρ/4))
  rw [state, smul_sub, smul_smul, smul_smul] at hmul
  have h1 : R/(ρ/4) * (- (ρ/4) * ρ * T / 2) = -(ρ*R*T/2) := by field_simp
  have h2 : R/(ρ/4) * - (ρ/4/R) = -1 := by field_simp
  rw [h1, h2, neg_smul, neg_one_smul, sub_neg_eq_add, add_comm, ← sub_eq_add_neg] at hmul
  exact hmul

end ThinTrees.Form
