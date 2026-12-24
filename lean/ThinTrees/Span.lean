module

public import ThinTrees.Coordinates

@[expose] public section

/-! # Counting coordinate directions by projecting on a span -/

noncomputable section
namespace ThinTrees.Form
open Finset
variable {E : Type} [Fintype E] (W : Submodule ℝ (EuclideanSpace ℝ E))

/-- Squared projection of a coordinate unit vector. -/
def leverage (e : E) : ℝ :=
  ∑ i, (((stdOrthonormalBasis ℝ W i : W) : EuclideanSpace ℝ E) e)^2

theorem leverage_nn (e : E) : 0 ≤ leverage W e := sum_nonneg fun _ _ => sq_nonneg _

theorem sum_leverage : ∑ e, leverage W e = Module.finrank ℝ W := by
  let B := stdOrthonormalBasis ℝ W
  have hn (i) : ∑ e, ((B i : EuclideanSpace ℝ E) e)^2 = 1 := by
    have hi : ‖(B i : EuclideanSpace ℝ E)‖ = 1 := B.orthonormal.norm_eq_one i
    have hi2 : ‖(B i : EuclideanSpace ℝ E)‖^2 = 1 := by rw [hi,one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hi2
    simpa only [Real.norm_eq_abs,sq_abs] using hi2
  unfold leverage
  rw [sum_comm]
  simp only [show stdOrthonormalBasis ℝ W = B from rfl,hn,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one]

theorem coord_leverage (e : E) {v : EuclideanSpace ℝ E} (hv : v ∈ W) :
    (v e)^2 ≤ ‖v‖^2 * leverage W e := by
  let B := stdOrthonormalBasis ℝ W
  let z : W := ⟨v,hv⟩
  let a := B.repr z
  have h : ∑ i, a i * (B i : EuclideanSpace ℝ E) e = v e := by
    have he := congrArg (fun x : W => (x : EuclideanSpace ℝ E) e) (B.sum_repr z)
    simpa [a,Submodule.coe_sum,WithLp.ofLp_sum,Finset.sum_apply,z] using he
  have hh : ∑ i, a i ^ 2 = ‖v‖^2 := by
    have hn : ‖a‖ = ‖v‖ := B.repr.norm_map z
    have hn2 : ‖a‖^2 = ‖v‖^2 := by rw [hn]
    rw [EuclideanSpace.norm_sq_eq] at hn2
    simpa only [Real.norm_eq_abs,sq_abs] using hn2
  have hs := sum_mul_sq_le_sq_mul_sq univ (fun i => a i)
    (fun i => (B i : EuclideanSpace ℝ E) e)
  rw [h,hh] at hs
  exact hs

theorem near_leverage {u r : ℝ} (hu : 1 ≤ u) (hr : 0 < r)
    (e : E) (x y a b : EuclideanSpace ℝ E) (ha : a ∈ W) (hb : b ∈ W)
    (hl : r ≤ u * ((x-y) e)^2) (hd : ‖x-y‖^2 ≤ 4*r)
    (hx : ‖x-a‖^2 ≤ 1/(64*u)*r) (hy : ‖y-b‖^2 ≤ 1/(64*u)*r) :
    1 ≤ 10 * u * leverage W e := by
  have hu' : 0 < u := by linarith
  have hd' : ‖x-y‖ ≤ 2 * Real.sqrt r := by
    nlinarith only [hd, Real.sq_sqrt hr.le,Real.sqrt_nonneg r, norm_nonneg (x-y)]
  have hxy : Real.sqrt (r/u) ≤ |(x-y) e| := by
    rw [Real.sqrt_le_left (abs_nonneg _),sq_abs,div_le_iff₀ hu']
    linarith
  have hh (v : EuclideanSpace ℝ E) (hv : ‖v‖^2 ≤ 1/(64*u)*r) :
      ‖v‖ ≤ Real.sqrt (r/u)/8 := by
    rw [show 1/(64*u)*r = r/u/64 by ring] at hv
    nlinarith only [hv,Real.sq_sqrt (show 0 ≤ r/u by positivity),Real.sqrt_nonneg (r/u),
      norm_nonneg v]
  have hs := Real.sqrt_le_sqrt (div_le_self hr.le hu)
  have hx' := hh _ hx
  have hy' := hh _ hy
  have hupp : ‖a-b‖ ≤ 9/4 * Real.sqrt r := by
    have h1 := norm_sub_le_norm_sub_add_norm_sub a x b
    rw [norm_sub_rev a x] at h1
    linarith only [h1,norm_sub_le_norm_sub_add_norm_sub x y b,hd',hx',hy',hs]
  have hlo : 3/4 * Real.sqrt (r/u) ≤ |(a-b) e| := by
    have hx₁ : |(x-a) e| ≤ Real.sqrt (r/u)/8 :=
      (show |(x-a) e| ≤ ‖x-a‖ by simpa using PiLp.norm_apply_le (x-a) e).trans hx'
    have hy₁ : |(y-b) e| ≤ Real.sqrt (r/u)/8 :=
      (show |(y-b) e| ≤ ‖y-b‖ by simpa using PiLp.norm_apply_le (y-b) e).trans hy'
    simp only [PiLp.sub_apply] at *
    rcases le_total (x e) (y e) with he|he
    · rw [abs_of_nonpos (sub_nonpos.mpr he)] at hxy
      linarith only [hxy,(abs_le.mp hx₁).1,(abs_le.mp hy₁).2,neg_le_abs (a e-b e)]
    · rw [abs_of_nonneg (sub_nonneg.mpr he)] at hxy
      linarith only [hxy,(abs_le.mp hx₁).2,(abs_le.mp hy₁).1,le_abs_self (a e-b e)]
  have hmain : (3/4 * Real.sqrt (r/u))^2 ≤ ‖a-b‖^2 * leverage W e := (pow_le_pow_left₀ (by positivity) hlo 2).trans (by
    rw [sq_abs]; exact coord_leverage W e (W.sub_mem ha hb))
  have hmain' := hmain.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hupp 2) (leverage_nn W e))
  rw [mul_pow,mul_pow,Real.sq_sqrt hr.le,Real.sq_sqrt (by positivity)] at hmain'
  field_simp at hmain'
  linarith [mul_nonneg hu'.le (leverage_nn W e)]

end ThinTrees.Form
