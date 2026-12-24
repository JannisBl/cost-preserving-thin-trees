module

public import ThinTrees.ThresholdRows

@[expose] public section

/-! Soundness and completeness of the finite explicit row scan. -/

noncomputable section
namespace ThinTrees.Threshold
open Matrix Midpoint Midpoint.Program
open scoped Classical
variable {E G D : Type} [Fintype E] [DecidableEq E]
  (P : Program (E × Bool) E G D) (σ : E → ℝ) (U : Finset E)
  (β : ℚ) (x : Chart.K E G D → ℚ)

omit [Fintype E] [DecidableEq E] in
private theorem besselAffine (X : Point (E × Bool) E G D) (i : G) :
    AffineTest (P.besselPlane U X i) := by
  intro Y Z a b hab
  have hsum : (∑ e ∈ U,
      (2*X.r i e*(a*Y.r i e + b*Z.r i e) - X.r i e^2)) =
      a * (∑ e ∈ U, (2*X.r i e*Y.r i e - X.r i e^2)) +
      b * (∑ e ∈ U, (2*X.r i e*Z.r i e - X.r i e^2)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    linarith only [congrArg (fun t => t * X.r i e ^ 2) hab]
  simp only [besselPlane, mix, hsum]
  linarith only [congrArg (fun t => t * X.u i ^ 2) hab]

set_option maxHeartbeats 1600000 in
theorem value_affine (r : Row E G D) : AffineTest (value P σ U β x r) := by
  intro Y Z a b hab
  cases r with
  | bessel i => exact besselAffine P U _ i Y Z a b hab
  | psd d =>
    simp [value,mix,Matrix.add_mulVec,Matrix.smul_mulVec,dotProduct_add,dotProduct_smul]
  | target =>
    simp only [value,mix_objective]
    linarith only [congrArg (fun t => t * (β:ℝ)) hab]
  | _ =>
    simp only [value,mix,psi,Program.read,tangentPlane,Matrix.add_apply,Matrix.sub_apply,
      Matrix.smul_apply,smul_eq_mul]
    try split
    all_goals
      rw [show b = 1-a by linarith only [hab]]
      ring

private theorem support (s t : ℝ) : 2*s*t - s^2 ≤ t^2 := by
  linarith only [sq_nonneg (s-t)]

theorem value_valid (r : Row E G D) (Y : Point (E × Bool) E G D)
    (hy : P.Feasible σ U Y) (hb : β ≤ P.objective Y.N Y.s) :
    0 ≤ value P σ U β x r Y := by
  let X := Chart.decode P σ U (Chart.cast x)
  cases r with
  | nn i j => exact hy.semi.nn i j
  | tri i j k => exact sub_nonneg.mpr (hy.semi.tri i j k)
  | diameter i j => exact sub_nonneg.mpr (hy.diameter i j)
  | lower e => exact (hy.score_box e).1
  | prize e => exact sub_nonneg.mpr (le_min_iff.mp (hy.score_box e).2).1
  | edge e => exact sub_nonneg.mpr (le_min_iff.mp (hy.score_box e).2).2
  | subN a i j => exact (hy.sub a).nn i j
  | subT a i j k => exact sub_nonneg.mpr ((hy.sub a).tri i j k)
  | resN a i j => exact (hy.residual a).nn i j
  | resT a i j k => exact sub_nonneg.mpr ((hy.residual a).tri i j k)
  | uLo a => exact (hy.u_box a).1
  | uHi a => exact sub_nonneg.mpr (hy.u_box a).2
  | cLo a => exact (hy.c_box a).1
  | cHi a => exact sub_nonneg.mpr (hy.c_box a).2
  | qc a => exact sub_nonneg.mpr (hy.qc a)
  | psi a => exact sub_nonneg.mpr (hy.psi_le a)
  | own a => exact sub_nonneg.mpr (hy.own a)
  | bessel i =>
    have hsum := Finset.sum_le_sum (s := U) (fun e _ => support (X.r i e) (Y.r i e))
    change 0 ≤ P.besselPlane U X i Y
    unfold besselPlane
    linarith only [hsum,support (X.u i) (Y.u i),hy.bessel i]
  | tangent i j e =>
    simp only [value]
    split
    · rename_i hij
      have hq := div_nonneg (P.grid_pos j).le (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) P.A_pos.le)
      exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left (support _ _) hq).trans
        (hy.tangent i j hij e))
    exact le_rfl
  | psd d =>
    simpa only [value,star_trivial] using (hy.psd d).dotProduct_mulVec_nonneg (Chart.cast (witness x d))
  | kernel d i j =>
    simp only [value]
    split
    · exact sub_nonneg.mpr (hy.kernel _ _ _ (by assumption))
    exact le_rfl
  | score d e =>
    simp only [value]
    split
    · exact sub_nonneg.mpr (hy.score _ _ (by assumption))
    exact le_rfl
  | target => exact sub_nonneg.mpr hb

private theorem psd_of_row (d : D)
    (h : 0 ≤ value P σ U β x (.psd d) (Chart.decode P σ U (Chart.cast x))) :
    ((Chart.decode P σ U (Chart.cast x)).K d).PosSemidef := by
  let M := Chart.project (Chart.Kidx d) 1 x
  have he : (Chart.decode P σ U (Chart.cast x)).K d =
      Optimization.Symmetric.realMatrix M := by
    ext i j
    simp [Chart.decode,Chart.cast,M,Chart.project,Optimization.Symmetric.realMatrix,
      apply_ite (fun q : ℚ => (q:ℝ))]
  have hs := (Chart.slice P σ U (Chart.cast x)).K_symm d
  rw [he] at hs ⊢
  cases ho : RationalPSD.test M with
  | none => exact RationalPSD.accept M hs ho
  | some v =>
    have hv : witness x d = v := by unfold witness; rw [show RationalPSD.test _ = _ from ho]; rfl
    simp only [value,he,hv] at h
    exact ((RationalPSD.reject M hs ho).not_ge h).elim

theorem complete
    (hv : ∀ r, 0 ≤ value P σ U β x r (Chart.decode P σ U (Chart.cast x))) :
    let X := Chart.decode P σ U (Chart.cast x)
    P.Explicit σ U X ∧ β ≤ P.objective X.N X.s := by
  intro X
  have hs := Chart.slice P σ U (Chart.cast x)
  refine ⟨?_, sub_nonneg.mp (hv .target)⟩
  refine {
    semi := ⟨fun i j => hv (.nn i j), hs.N_symm, hs.N_diag,
      fun i j k => sub_nonneg.mp (hv (.tri i j k))⟩
    diameter := fun i j => sub_nonneg.mp (hv (.diameter i j))
    score_box := fun e => ⟨hv (.lower e),le_min (sub_nonneg.mp (hv (.prize e)))
      (sub_nonneg.mp (hv (.edge e)))⟩
    sub := fun a => ⟨fun i j => hv (.subN a i j), hs.D_symm a, hs.D_diag a,
      fun i j k => sub_nonneg.mp (hv (.subT a i j k))⟩
    residual := fun a => ⟨fun i j => hv (.resN a i j), ?_, ?_,
      fun i j k => sub_nonneg.mp (hv (.resT a i j k))⟩
    u_box := fun a => ⟨hv (.uLo a),sub_nonneg.mp (hv (.uHi a))⟩
    c_box := fun a => ⟨hv (.cLo a),sub_nonneg.mp (hv (.cHi a))⟩
    qc := fun a => sub_nonneg.mp (hv (.qc a))
    psi_le := fun a => sub_nonneg.mp (hv (.psi a))
    r_fixed := hs.r_fixed
    own := fun a => sub_nonneg.mp (hv (.own a))
    bessel := ?_
    tangent := ?_
    psd := fun d => psd_of_row P σ U β x d (hv (.psd d))
    diag := hs.K_diag
    kernel := ?_
    z_fixed := hs.z_fixed
    score := ?_ }
  · intro i j
    unfold X
    simp only [Matrix.sub_apply, hs.N_symm i j, hs.D_symm a i j]
  · intro i
    unfold X
    simp [hs.N_diag,hs.D_diag]
  · intro a
    have h : 0 ≤ P.besselPlane U X a X := hv (.bessel a)
    have he (u : ℝ) : 2*u*u - u^2 = u^2 := by ring
    simp only [besselPlane,he] at h
    linarith only [h]
  · intro a b hab e
    have h : 0 ≤ P.tangentPlane X a b e X := by
      simpa only [value,ite_eq_left hab] using hv (.tangent a b e)
    unfold tangentPlane at h
    linarith only [h]
  · intro d i j hij
    apply sub_nonneg.mp
    simpa only [value,ite_eq_left hij] using hv (.kernel d i j)
  · intro d e he
    apply sub_nonneg.mp
    simpa only [value,ite_eq_left he] using hv (.score d e)

end ThinTrees.Threshold
