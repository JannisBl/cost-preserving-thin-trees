module

public import Mathlib
@[expose] public section

/-!
# Matrix inequalities for the cluster bound (Lemma 3.5)

The tangent inequality for log determinant is obtained by factoring the PSD
increment and applying the scalar tangent inequality to the resulting spectrum.
-/

noncomputable section
namespace ThinTrees.Clusters

open Matrix
open scoped MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {B R : Matrix ι ι ℝ}

/-- Diagonalize before adding the identity. -/
lemma logdet_spectral (hB : B.PosSemidef) :
    Real.log (1 + B).det = ∑ i, Real.log (1 + hB.1.eigenvalues i) := by
  have he : (1 + B).det = ∏ i, (1 + hB.1.eigenvalues i) := by
    conv_lhs =>
      rw [hB.1.spectral_theorem, ← map_one (Unitary.conjStarAlgAut ℝ _ hB.1.eigenvectorUnitary),
        ← map_add, Unitary.conjStarAlgAut_apply, det_mul_comm, ← Matrix.mul_assoc]
    simp only [Unitary.coe_star_mul_self, Matrix.one_mul]
    rw [← Matrix.diagonal_one, Matrix.diagonal_add, Matrix.det_diagonal]
    simp
  rw [he, Real.log_prod]
  exact fun i _ ↦ (by linarith [hB.eigenvalues_nonneg i] : 0 < 1 + hB.1.eigenvalues i).ne'

lemma logdet_le_trace (hB : B.PosSemidef) :
    Real.log (1 + B).det ≤ B.trace := by
  rw [logdet_spectral hB, hB.1.trace_eq_sum_eigenvalues]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h := Real.log_le_sub_one_of_pos (by linarith [hB.eigenvalues_nonneg i] :
    0 < 1 + hB.1.eigenvalues i)
  simpa using h

/-- The tangent to log(1+x) at y. -/
private lemma tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.log (1 + x) ≤ Real.log (1 + y) - y / (1 + y) + x / (1 + y) := by
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < (1 + x) / (1 + y))
  rw [Real.log_div (by positivity) (by positivity)] at h
  have he : (1 + x) / (1 + y) - 1 = -y / (1 + y) + x / (1 + y) := by
    field_simp
    ring
  rw [he, neg_div] at h
  linarith

/-- Summing the tangent inequality over the nonzero eigenvalues gives the
rank-sensitive bound even if the actual rank is strictly below the budget. -/
lemma logdet_rank (hB : B.PosSemidef) {r t : ℝ} (hr : 0 < r)
    (hrank : (B.rank : ℝ) ≤ r) (htr : B.trace ≤ t) :
    Real.log (1 + B).det ≤ r * Real.log (1 + t / r) := by
  classical
  let f := hB.1.eigenvalues
  let s := Finset.univ.filter fun i ↦ f i ≠ 0
  let y := t / r
  let c := Real.log (1 + y) - y / (1 + y)
  have hy : 0 ≤ y := div_nonneg (hB.trace_nonneg.trans htr) hr.le
  have hc : 0 ≤ c := by simpa [c] using tangent (by norm_num : (0:ℝ) ≤ 0) hy
  have ht : ∑ i ∈ s, f i ≤ t := by
    rw [hB.1.trace_eq_sum_eigenvalues] at htr
    simpa [s, f, Finset.sum_filter_ne_zero] using htr
  have hs : (s.card : ℝ) ≤ r := by
    rw [hB.1.rank_eq_card_non_zero_eigs, Fintype.card_subtype] at hrank
    exact hrank
  rw [logdet_spectral hB]
  calc
    _ = ∑ i ∈ s, Real.log (1 + f i) := by
      refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro i _ hi
      have hf : f i = 0 := by simpa [s] using hi
      simp [show hB.1.eigenvalues i = 0 from hf]
    _ ≤ ∑ i ∈ s, (c + f i / (1 + y)) :=
      Finset.sum_le_sum fun i _ ↦ tangent (hB.eigenvalues_nonneg i) hy
    _ = s.card * c + (∑ i ∈ s, f i) / (1 + y) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_div]
    _ ≤ r * c + t / (1 + y) :=
      add_le_add (mul_le_mul_of_nonneg_right hs hc) (div_le_div_of_nonneg_right ht (by positivity))
    _ = r * Real.log (1 + t / r) := by
      have he : t / (1 + y) = r * (y / (1 + y)) := by
        rw [← mul_div_assoc, show r * y = t from mul_div_cancel₀ t hr.ne']
      rw [he]
      unfold c y
      ring

/-- Matrix form of (1+B)⁻¹ ≤ 1. -/
lemma inv_complement (hB : B.PosSemidef) : (1 - (1 + B)⁻¹).PosSemidef := by
  let A := 1 + B
  have hA : A.PosDef := PosDef.one.add_posSemidef hB
  have hunit := isUnit_iff_isUnit_det A |>.mp hA.isUnit
  have he : B + Bᴴ * B = A * A - A := by
    rw [hB.1.eq]
    unfold A
    noncomm_ring
  have h := (hB.add (posSemidef_conjTranspose_mul_self B)).conjTranspose_mul_mul_same A⁻¹
  rw [hA.inv.isHermitian.eq, he, Matrix.mul_sub, ← Matrix.mul_assoc, nonsing_inv_mul A hunit,
    Matrix.one_mul, Matrix.sub_mul, mul_nonsing_inv A hunit, Matrix.one_mul] at h
  exact h

/-- Supporting plane for log determinant in a positive semidefinite direction. -/
lemma logdet_tangent (hB : B.PosSemidef) (hR : R.PosSemidef) :
    Real.log (1 + (B + R)).det ≤ Real.log (1 + B).det + ((1 + B)⁻¹ * R).trace ∧
      ((1 + B)⁻¹ * R).trace ≤ R.trace := by
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hR.nonneg
  rw [star_eq_conjTranspose] at hC
  let A := 1 + B
  have hA : A.PosDef := PosDef.one.add_posSemidef hB
  have hu := (isUnit_iff_isUnit_det A).mp hA.isUnit
  have hps := hA.inv.posSemidef.mul_mul_conjTranspose_same C
  have he : (A + R).det = A.det * (1 + C * A⁻¹ * Cᴴ).det := by
    calc
      _ = (A * (1 + A⁻¹ * R)).det := by
        rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, mul_nonsing_inv A hu, Matrix.one_mul]
      _ = _ := by
        rw [det_mul, hC, ← Matrix.mul_assoc, det_one_add_mul_comm, ← Matrix.mul_assoc]
  have ht : (A⁻¹ * R).trace = (C * A⁻¹ * Cᴴ).trace := by
    rw [hC, ← Matrix.mul_assoc, trace_mul_cycle]
  rw [← add_assoc, he, Real.log_mul hA.det_pos.ne' (PosDef.one.add_posSemidef hps).det_pos.ne', ht]
  refine ⟨add_le_add le_rfl (logdet_le_trace hps), ?_⟩
  have hn := ((inv_complement hB).mul_mul_conjTranspose_same C).trace_nonneg
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, trace_sub] at hn
  rw [hC, trace_mul_comm Cᴴ C]
  exact sub_nonneg.mp hn

end ThinTrees.Clusters
