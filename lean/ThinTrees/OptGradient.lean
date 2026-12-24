module

public import ThinTrees.OptConcave
public import ThinTrees.ClustersDet

@[expose] public section

/-! # Uniform log determinant gradient bound on the interior ball -/

noncomputable section
namespace ThinTrees.Optimization
open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℝ}

/-- On any selected subset of positions, the squared Frobenius norm of
the log determinant gradient is at most the number of selected positions. -/
theorem gradient_sq (h : A.PosSemidef) :
    ∑ i, ∑ j, ((1 + A)⁻¹ i j)^2 ≤ (Fintype.card ι : ℝ) := by
  let X := 1 + A
  have hx : X.PosDef := PosDef.one.add_posSemidef h
  have hu := (isUnit_iff_isUnit_det X).mp hx.isUnit
  have hp := h.conjTranspose_mul_mul_same X⁻¹
  rw [hx.inv.isHermitian.eq, show A = X - 1 by unfold X; abel,
    Matrix.mul_sub,nonsing_inv_mul X hu, Matrix.mul_one, Matrix.sub_mul,Matrix.one_mul] at hp
  have htr := ((show (1 - X⁻¹).PosSemidef from Clusters.inv_complement h).add hp).trace_nonneg
  rw [sub_add_sub_cancel,trace_sub,trace_one,sub_nonneg] at htr
  have hs (i j : ι) : (X⁻¹) j i = (X⁻¹) i j := by
    simpa using hx.inv.isHermitian.apply i j
  refine le_trans (le_of_eq ?_) htr
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    change (X⁻¹ i j)^2 = X⁻¹ i j * X⁻¹ j i
    rw [hs i j, sq]

/-- Apply the gradient at the perturbed kernel to compare its entropy
with that at the center. The entrywise radius controls the Frobenius
distance simultaneously for all principal restrictions. -/
theorem logdet_variation (ha : A.PosSemidef) (hb : B.PosSemidef)
    {δ : ℝ} (hδ : 0 ≤ δ) (hc : ∀ i j, |A i j - B i j| ≤ δ) :
    Real.log (1+B).det ≤ Real.log (1+A).det +
      δ/2*((Fintype.card ι : ℝ) + (Fintype.card ι : ℝ)^2) := by
  have h := logdet_support (PosDef.one.add_posSemidef ha) (PosDef.one.add_posSemidef hb)
  rw [add_sub_add_left_eq_sub] at h
  apply h.trans
  apply add_le_add_right
  let Y := (1+A)⁻¹
  calc
    _ ≤ ∑ i, ∑ j, δ/2*((Y i j)^2 + 1) := by
      simp only [trace,diag_apply,Matrix.mul_apply,Matrix.sub_apply]
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_sub_comm]
      refine (mul_le_mul_of_nonneg_left (hc j i) (abs_nonneg _)).trans ?_
      change |Y i j| * δ ≤ _
      nlinarith only [mul_nonneg hδ (sq_nonneg (|Y i j| - 1)),
        congrArg (fun z => δ*z) (sq_abs (Y i j))]
    _ = δ/2*((∑ i, ∑ j, Y i j ^ 2) + (Fintype.card ι : ℝ)^2) := by
      simp [← mul_sum,sum_add_distrib,sq]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_left (gradient_sq ha) _) (by positivity)

end ThinTrees.Optimization
