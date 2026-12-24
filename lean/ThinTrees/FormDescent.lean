module

public import ThinTrees.FormCurvature

@[expose] public section

/-! # One step of the matrix response potential -/

noncomputable section
namespace ThinTrees.Form

open Matrix NormedSpace
open scoped Matrix.Norms.Operator

/-- Apply the curvature bound twice, first to control the slope and then
to control the change in the logarithm. -/
private theorem log_growth {f f' f'' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (hd' : ∀ x, HasDerivAt f' (f'' x) x) (hf : ∀ x, 0 < f x)
    (hh : ∀ x, f'' x ≤ f x) {η : ℝ} (hη : 0 ≤ η) :
    Real.log (f η) ≤ Real.log (f 0) + η * (f' 0 / f 0) + η^2 / 2 := by
  let r := fun x => f' x / f x
  have hlog (x) : HasDerivAt (fun t => Real.log (f t)) (r x) x := (hd x).log (hf x).ne'
  have hder (x) : HasDerivAt (fun t => r t - t)
      ((f'' x * f x - f' x * f' x) / (f x)^2 - 1) x :=
    ((hd' x).div (hd x) (hf x).ne').sub (hasDerivAt_id' x)
  have hanti : Antitone (fun t => r t - t) := by
    apply antitone_of_hasDerivAt_nonpos hder
    intro x
    apply sub_nonpos.mpr
    rw [div_le_iff₀ (pow_pos (hf x) 2)]
    nlinarith only [mul_le_mul_of_nonneg_right (hh x) (hf x).le, sq_nonneg (f' x)]
  let g := fun t => Real.log (f t) - t * r 0 - t ^ 2 / 2
  have hg (x) : HasDerivAt g (r x - x - r 0) x := by
    convert ((hlog x).sub ((hasDerivAt_id' x).mul_const (r 0))).sub
      (((hasDerivAt_id' x).pow 2).div_const 2) using 1
    ring
  have hganti : AntitoneOn g (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun x _ => (hg x).continuousAt.continuousWithinAt)
      (fun x _ => (hg x).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [(hg x).deriv]
    linarith only [hanti (show 0 ≤ x from interior_subset hx)]
  have h := hganti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hη) hη
  simp only [g, r] at h
  linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Trace inner product of the normalized ideal test with the normalized response. -/
def payoff (H G : Matrix ι ι ℝ) := (exp H * G).trace / (exp H).trace

theorem descent {H G : Matrix ι ι ℝ} (hh : H.IsHermitian) (hg : G.IsHermitian)
    (hg2 : (1-G^2).PosSemidef) {ρ : ℝ} (hρ : 0 < ρ)
    (hpay : 15 * ρ / 16 ≤ payoff H G) :
    potential (H - (ρ/4) • G) ≤
      potential H - 15 * (ρ/4) * ρ / 16 + (ρ/4)^2 / 2 := by
  have hg' : (-G).IsHermitian := hg.neg
  have hg2' : (1-(-G)^2).PosSemidef := by rwa [neg_sq]
  have hs (s : ℝ) : (H + s • (-G)).IsHermitian :=
    hh.add (hg'.smul (star_trivial _))
  have h := log_growth (trace_derivative H (-G)) (trace_second_derivative H (-G))
    (fun s => trace_exp_pos (hs s)) (fun s => second_le (hs s) hg' hg2')
    (by positivity : 0 ≤ ρ/4)
  simp only [zero_smul, sub_zero, smul_neg, ← sub_eq_add_neg, mul_neg, Matrix.trace_neg,
    neg_div] at h
  unfold potential
  unfold payoff at hpay
  linarith only [h, mul_le_mul_of_nonneg_left hpay hρ.le]

end ThinTrees.Form
