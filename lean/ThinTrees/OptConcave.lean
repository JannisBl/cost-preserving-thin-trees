module

public import ThinTrees.Entropy

@[expose] public section

/-! # Log determinant support planes and concavity for weak optimization -/

noncomputable section
namespace ThinTrees.Optimization

open Matrix
open scoped MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℝ}

/-- The supporting hyperplane has rational coefficients on rational queries. -/
theorem logdet_support (ha : A.PosDef) (hb : B.PosDef) :
    Real.log B.det ≤ Real.log A.det + (A⁻¹ * (B - A)).trace := by
  let R := CFC.sqrt A⁻¹
  have hr : R.PosDef := Matrix.isStrictlyPositive_iff_posDef.mp
    (IsStrictlyPositive.sqrt A⁻¹ ha.inv.isStrictlyPositive)
  have hr2 : R * R = A⁻¹ := by
    rw [← sq]
    exact CFC.sq_sqrt A⁻¹ ha.inv.posSemidef.nonneg
  have hp : (R * B * R).PosDef := by
    apply hr.isUnit.posDef_star_right_conjugate_iff.mpr at hb
    rwa [Matrix.star_eq_conjTranspose, hr.isHermitian.eq] at hb
  have hd : (R * B * R).det = A.det⁻¹ * B.det := by
    rw [← Ring.inverse_eq_inv, ← Matrix.det_nonsing_inv, ← hr2]
    simp only [Matrix.det_mul]
    ring
  have ht : (R * B * R).trace = (A⁻¹ * B).trace := by
    rw [← hr2, Matrix.trace_mul_cycle R B R]
  have hs := logdet_le_trace_sub_card hp
  rw [hd, ht, Real.log_mul (inv_ne_zero ha.det_pos.ne') hb.det_pos.ne', Real.log_inv] at hs
  rw [Matrix.mul_sub, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp ha.isUnit),
    Matrix.trace_sub, Matrix.trace_one]
  linarith

theorem logdet_concave (ha : A.PosSemidef) (hb : B.PosSemidef) {a b : ℝ}
    (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b) (hs : a + b = 1) :
    a * Real.log (1 + A).det + b * Real.log (1 + B).det ≤
      Real.log (1 + (a • A + b • B)).det := by
  let H := 1 + (a • A + b • B)
  have hp : H.PosDef := PosDef.one.add_posSemidef ((ha.smul ha₀).add (hb.smul hb₀))
  have hA := logdet_support hp (PosDef.one.add_posSemidef ha)
  have hB := logdet_support hp (PosDef.one.add_posSemidef hb)
  have hm : a • (1 + A - H) + b • (1 + B - H) = (0 : Matrix ι ι ℝ) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hs, one_smul,
      smul_add, smul_add, add_add_add_comm, ← add_smul, hs, one_smul]
    exact sub_self _
  have ht := congrArg (fun M => (H⁻¹ * M).trace) hm
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
    smul_eq_mul, Matrix.mul_zero, Matrix.trace_zero] at ht
  change _ ≤ Real.log H.det
  linarith only [mul_le_mul_of_nonneg_left hA ha₀, mul_le_mul_of_nonneg_left hB hb₀,
    ht, congrArg (fun x => x * Real.log H.det) hs]

end ThinTrees.Optimization
