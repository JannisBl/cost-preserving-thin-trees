module

public import ThinTrees.FormTaylorMatrix

@[expose] public section

/-! # Payoff of the normalized Taylor test in Section 2.6 -/

noncomputable section
namespace ThinTrees.Form.Taylor

open Matrix NormedSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H G : Matrix ι ι ℝ}

private theorem diag_unit (U : unitary (Matrix ι ι ℝ)) (hg : G.IsHermitian)
    (h2 : (1-G^2).PosSemidef) (i : ι) :
    |((Unitary.conjStarAlgAut ℝ _ U).symm G) i i| ≤ 1 := by
  let A := Unitary.conjStarAlgAut ℝ _ U
  let W := A.symm G
  have he : A W = G := A.apply_symm_apply G
  obtain ⟨hl,hu⟩ := unit_range hg h2
  have hp : (1+W).PosSemidef := by
    have h : (A (1+W)).PosSemidef := by rw [map_add, map_one, he]; simpa using hl
    unfold A at h
    rwa [Unitary.conjStarAlgAut_apply,
      Unitary.isUnit_coe.posSemidef_star_right_conjugate_iff] at h
  have hm : (1-W).PosSemidef := by
    have h : (A (1-W)).PosSemidef := by rw [map_sub, map_one, he]; simpa using hu
    unfold A at h
    rwa [Unitary.conjStarAlgAut_apply,
      Unitary.isUnit_coe.posSemidef_star_right_conjugate_iff] at h
  have hl' := hp.diag_nonneg (i := i)
  have hu' := hm.diag_nonneg (i := i)
  rw [Matrix.add_apply, Matrix.one_apply_eq] at hl'
  rw [Matrix.sub_apply, Matrix.one_apply_eq] at hu'
  change |W i i| ≤ 1
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem eigen_payoff (U : unitary (Matrix ι ι ℝ)) (d : ι → ℝ) (G : Matrix ι ι ℝ) :
    let A := Unitary.conjStarAlgAut ℝ _ U
    (A (diagonal d) * G).trace / (A (diagonal d)).trace =
      ∑ i, d i / (∑ j, d j) * (A.symm G) i i := by
  intro A
  have hmul : A (diagonal d) * G = A (diagonal d * A.symm G) := by
    rw [map_mul, A.apply_symm_apply]
  rw [hmul]
  unfold A
  rw [trace_conjugate, trace_conjugate, Matrix.trace_diagonal, Matrix.trace, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, Matrix.diagonal_mul]
  ring

/-- Adding tI to H leaves the exact normalized test unchanged. -/
private theorem shift (hh : H.IsHermitian) (G : Matrix ι ι ℝ) (t : ℝ) :
    payoff H G = ∑ i, Real.exp (hh.eigenvalues i+t) /
      (∑ j, Real.exp (hh.eigenvalues j+t)) *
        ((Unitary.conjStarAlgAut ℝ _ hh.eigenvectorUnitary).symm G) i i := by
  let U := Unitary.conjStarAlgAut ℝ _ hh.eigenvectorUnitary
  have hu : H = U (diagonal hh.eigenvalues) := by simpa [U] using hh.spectral_theorem
  have he : exp H = U (diagonal (fun i => Real.exp (hh.eigenvalues i))) := by
    conv_lhs => rw [hu]
    unfold U
    rw [exp_conjugate, Matrix.exp_diagonal]
    congr 2
    funext i
    simp only [Pi.coe_exp, Real.exp_eq_exp_ℝ]
  rw [payoff, he]
  apply (eigen_payoff _ _ _).trans
  apply Finset.sum_congr rfl
  intro i _
  simp only [Real.exp_add, ← Finset.sum_mul]
  rw [mul_div_mul_right _ _ (Real.exp_pos _).ne']

variable [Nonempty ι]

/-- The sum of absolute eigenvalue errors after normalization is ≤ ρ/16.
Both matrices are diagonal in the eigenbasis of H. -/
theorem trace_error {t ρ : ℝ} {n : ℕ} (hh : H.IsHermitian) (hr : InRange H t)
    (hs : Sufficient t ρ n) :
    let x i := polynomial n (hh.eigenvalues i+t)
    let y i := Real.exp (hh.eigenvalues i+t)
    ∑ i, |x i / (∑ j, x j) - y i / (∑ j, y j)| ≤ ρ/16 := by
  intro x y
  have hp (i : ι) : 0 < x i := positive hs.1 (spectrum hh hr i).1
  have hy (i : ι) : x i ≤ y i := below (spectrum hh hr i).1 n
  have he (i : ι) : y i - x i ≤ (ρ/32)*y i :=
    error hs (spectrum hh hr i).1 (spectrum hh hr i).2
  exact (normalized_error hp hy he).trans_eq (by ring)

theorem payoff_error {t ρ : ℝ} {n : ℕ} (hh : H.IsHermitian) (hr : InRange H t)
    (hs : Sufficient t ρ n) (hg : G.IsHermitian) (h2 : (1-G^2).PosSemidef) :
    |(partialExp H t n * G).trace / (partialExp H t n).trace - payoff H G| ≤ ρ/16 := by
  rw [partial_spectral hh, eigen_payoff, shift hh G t, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (trace_error hh hr hs)
  apply Finset.sum_le_sum
  intro i _
  rw [← sub_mul, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (diag_unit _ hg h2 i)

end ThinTrees.Form.Taylor
