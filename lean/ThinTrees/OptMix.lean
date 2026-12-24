module

public import ThinTrees.OptConcave
public import ThinTrees.OptBounds

@[expose] public section

/-! # Mixing an accepted query or a feasible optimizer with the center -/

noncomputable section
namespace ThinTrees.Midpoint

variable {V E G B : Type*}

/-- Affine combination on the entire tuple, including dependent coordinates. -/
def mix (a b : ℝ) (X Y : Point V E G B) : Point V E G B where
  N := a • X.N + b • Y.N
  s e := a * X.s e + b * Y.s e
  u i := a * X.u i + b * Y.u i
  c i := a * X.c i + b * Y.c i
  D i := a • X.D i + b • Y.D i
  r i e := a * X.r i e + b * Y.r i e
  K j := a • X.K j + b • Y.K j
  z j e := a * X.z j e + b * Y.z j e

namespace Program

variable {a b : ℝ} {P : Program V E G B} {σ : E → ℝ} {U : Finset E}
  {X Y : Point V E G B}

structure Weights (a b : ℝ) : Prop where
  left : 0 ≤ a
  right : 0 ≤ b
  total : a + b = 1

namespace Weights

variable (h : Weights a b)
include h

theorem le {x y u v : ℝ} (hx : x ≤ u) (hy : y ≤ v) : a*x + b*y ≤ a*u + b*v :=
  add_le_add (mul_le_mul_of_nonneg_left hx h.left) (mul_le_mul_of_nonneg_left hy h.right)

theorem const (x : ℝ) : a*x + b*x = x := by rw [← add_mul, h.total, one_mul]

theorem upper {x y z : ℝ} (hx : x ≤ z) (hy : y ≤ z) : a*x + b*y ≤ z :=
  (h.le hx hy).trans_eq (h.const _)

theorem nn {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ a*x + b*y :=
  add_nonneg (mul_nonneg h.left hx) (mul_nonneg h.right hy)

theorem sq (x y : ℝ) : (a*x + b*y)^2 ≤ a*x^2 + b*y^2 := by
  have he : (a*x + b*y)^2 + a*b*(x-y)^2 = a*x^2 + b*y^2 := by
    calc
      _ = (a+b)*(a*x^2 + b*y^2) := by ring
      _ = _ := by rw [h.total, one_mul]
  linarith only [he, mul_nonneg (mul_nonneg h.left h.right) (sq_nonneg (x-y))]

theorem sum_sq (F : Finset E) (x y : E → ℝ) :
    ∑ e ∈ F, (a*x e + b*y e)^2 ≤ a * (∑ e ∈ F, x e ^ 2) + b * (∑ e ∈ F, y e ^ 2) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => h.sq _ _

theorem semi {M N : Matrix V V ℝ} (hm : Semi M) (hn : Semi N) : Semi (a • M + b • N) where
  nn i j := h.nn (hm.nn i j) (hn.nn i j)
  symm i j := by simp only [Matrix.add_apply, Matrix.smul_apply, hm.symm i j, hn.symm i j]
  diag i := by simp [hm.diag, hn.diag]
  tri i j k := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linarith only [h.le (hm.tri i j k) (hn.tri i j k)]

theorem explicit (hx : P.Explicit σ U X) (hy : P.Explicit σ U Y) :
    P.Explicit σ U (mix a b X Y) where
  semi := h.semi hx.semi hy.semi
  diameter i j := h.upper (hx.diameter i j) (hy.diameter i j)
  score_box e := by
    obtain ⟨h₁,h₂⟩ := le_min_iff.mp (hx.score_box e).2
    obtain ⟨h₃,h₄⟩ := le_min_iff.mp (hy.score_box e).2
    exact ⟨h.nn (hx.score_box e).1 (hy.score_box e).1, le_min (h.upper h₁ h₃) (h.le h₂ h₄)⟩
  sub i := h.semi (hx.sub i) (hy.sub i)
  residual i := by
    convert h.semi (hx.residual i) (hy.residual i) using 1
    simp only [mix]
    module
  u_box i := ⟨h.nn (hx.u_box i).1 (hy.u_box i).1, h.upper (hx.u_box i).2 (hy.u_box i).2⟩
  c_box i := ⟨h.nn (hx.c_box i).1 (hy.c_box i).1, h.upper (hx.c_box i).2 (hy.c_box i).2⟩
  qc i := by
    have ht := h.le (hx.qc i) (hy.qc i)
    simp only [read, mix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at ht ⊢
    linarith only [ht]
  psi_le i := by
    have ht := h.le (hx.psi_le i) (hy.psi_le i)
    simp only [psi, read, mix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at ht ⊢
    linarith only [ht]
  r_fixed i e he := by
    simp only [mix, hx.r_fixed i e he, hy.r_fixed i e he]
    ring
  own i := by
    have ht := h.le (hx.own i) (hy.own i)
    simp only [read, mix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at ht ⊢
    linarith only [ht]
  bessel i := by
    simp only [mix]
    linarith only [h.sq (X.u i) (Y.u i), h.sum_sq U (X.r i) (Y.r i),
      h.le (hx.bessel i) (hy.bessel i)]
  tangent i j hij e := by
    have ht := h.le (hx.tangent i j hij e) (hy.tangent i j hij e)
    have hq := mul_le_mul_of_nonneg_left
      (h.sq (X.r i e - X.r j e) (Y.r i e - Y.r j e))
      (div_nonneg (P.grid_pos j).le (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) P.A_pos.le))
    simp only [psi, read, mix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at ht ⊢
    linarith only [ht, hq]
  psd j := ((hx.psd j).smul h.left).add ((hy.psd j).smul h.right)
  diag j i := by simp [mix, hx.diag, hy.diag, h.total]
  kernel j i k hik := by
    simp only [mix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linarith only [h.le (hx.kernel j i k hik) (hy.kernel j i k hik), h.total]
  z_fixed j e he := by
    simp only [mix, hx.z_fixed j e he, hy.z_fixed j e he, read, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    linarith only [congrArg (fun u => σ e * u) h.total]
  score j e he := by
    have ht := h.le (hx.score j e he) (hy.score j e he)
    simp only [read, mix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at ht ⊢
    linarith only [ht]

variable [DecidableEq E]

theorem margin (hx : P.Explicit σ U X) (hy : P.Explicit σ U Y) (j : B) (F : Finset E) :
    a * P.margin U X j F + b * P.margin U Y j F ≤ P.margin U (mix a b X Y) j F := by
  have hlog := Optimization.logdet_concave ((hx.psd j).submatrix (P.endpoints F))
    ((hy.psd j).submatrix (P.endpoints F)) h.left h.right h.total
  simp only [Program.margin, mix, Matrix.submatrix_add, Matrix.submatrix_smul, Pi.add_apply, Pi.smul_apply]
  linarith only [hlog, h.sum_sq (F ∩ U) (X.z j) (Y.z j)]

theorem feasible (hx : P.Feasible σ U X) (hy : P.Feasible σ U Y) :
    P.Feasible σ U (mix a b X Y) :=
  (h.explicit hx.explicit hy.explicit).feasible fun j F _ =>
    (h.nn (hx.margin j F) (hy.margin j F)).trans (h.margin hx.explicit hy.explicit j F)

end Weights

theorem mix_objective [Fintype E] (P : Program V E G B) (X Y : Point V E G B) (a b : ℝ) :
    P.objective (mix a b X Y).N (mix a b X Y).s =
      a * P.objective X.N X.s + b * P.objective Y.N Y.s := by
  simp only [objective, read, mix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

end Program
end ThinTrees.Midpoint
