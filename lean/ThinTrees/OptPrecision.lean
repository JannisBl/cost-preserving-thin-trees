module

public import ThinTrees.OptMix
public import ThinTrees.OptCenter

@[expose] public section

/-! # Weak feasibility and optimization precision in Lemma 3.6 -/

noncomputable section
namespace ThinTrees.Midpoint.Program

section Affine

variable {V E G B : Type*} {P : Program V E G B}
  {σ : E → ℝ} {U : Finset E} {X Y Z : Point V E G B} {a b : ℝ}

theorem Slice.mix (hx : P.Slice σ U X) (hy : P.Slice σ U Y) (hs : a+b=1) :
    P.Slice σ U (Midpoint.mix a b X Y) where
  N_symm i j := by simp only [Midpoint.mix, Matrix.add_apply, Matrix.smul_apply,
    hx.N_symm i j, hy.N_symm i j]
  N_diag i := by simp [Midpoint.mix, hx.N_diag, hy.N_diag]
  D_symm t i j := by simp only [Midpoint.mix, Matrix.add_apply, Matrix.smul_apply,
    hx.D_symm t i j, hy.D_symm t i j]
  D_diag t i := by simp [Midpoint.mix, hx.D_diag, hy.D_diag]
  r_fixed t e he := by
    simp only [Midpoint.mix, hx.r_fixed t e he, hy.r_fixed t e he]
    ring
  K_symm j := ((hx.K_symm j).smul (show IsSelfAdjoint a from star_trivial _)).add
    ((hy.K_symm j).smul (show IsSelfAdjoint b from star_trivial _))
  K_diag t i := by simp [Midpoint.mix, hx.K_diag, hy.K_diag, hs]
  z_fixed j e he := by
    simp only [Midpoint.mix, hx.z_fixed j e he, hy.z_fixed j e he, read, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    linarith only [congrArg (fun u => σ e * u) hs]

private theorem undo_coord {x y z ρ : ℝ} (hb : 0 < b) (h : |z - (a*x + b*y)| ≤ b*ρ) :
    |(-a/b*x + 1/b*z) - y| ≤ ρ := by
  rw [show -a/b*x + 1/b*z - y = (z - (a*x+b*y))/b by field_simp; ring,
    abs_div, abs_of_pos hb, div_le_iff₀ hb, mul_comm ρ b]
  exact h

/-- Invert the dilation about X in the full affine slice. The center of the
original ball is Y, and Z belongs to the scaled ball. -/
theorem unmix {ρ : ℝ} (hb : 0 < b) (hs : a+b=1)
    (hx : P.Slice σ U X) (hz : P.Slice σ U Z) (hc : Close (mix a b X Y) Z (b*ρ)) :
    ∃ W, P.Slice σ U W ∧ Close Y W ρ ∧ mix a b X W = Z := by
  refine ⟨mix (-a / b) (1/b) X Z, hx.mix hz ?_, ?_, ?_⟩
  · field_simp
    linarith
  · exact ⟨fun i j => undo_coord (a := a) hb (hc.N i j),
      fun e => undo_coord (a := a) hb (hc.s e), fun t => undo_coord (a := a) hb (hc.u t),
      fun t => undo_coord (a := a) hb (hc.c t), fun t i j => undo_coord (a := a) hb (hc.D t i j),
      fun t e => undo_coord (a := a) hb (hc.r t e), fun j i k => undo_coord (a := a) hb (hc.K j i k),
      fun j e => undo_coord (a := a) hb (hc.z j e)⟩
  · have h1 : b * (-a/b) = -a := mul_div_cancel₀ _ hb.ne'
    cases Z
    simp [mix, smul_add, smul_smul, h1, mul_inv_cancel₀ hb.ne', mul_add, ← mul_assoc]

end Affine

variable {E G B : Type*} [DecidableEq E] [Fintype E] [Fintype B]
  {P : Program (E × Bool) E G B} {σ : E → ℝ} {U : Finset E}
  {X : Point (E × Bool) E G B} {M ν β ω : ℝ}

/-- The exact threshold set contains a ball in the independent coordinates. -/
def ThresholdBall (P : Program (E × Bool) E G B) (σ : E → ℝ) (U : Finset E)
    (β ρ : ℝ) : Prop :=
  ∃ Z, P.Slice σ U Z ∧ ∀ W, P.Slice σ U W → Close Z W ρ →
    P.Feasible σ U W ∧ β ≤ P.objective W.N W.s

/-- Successful test at tolerance ω. -/
def Accepted (P : Program (E × Bool) E G B) (σ : E → ℝ) (U : Finset E)
    (β ω : ℝ) : Prop :=
  ∃ X, P.Explicit σ U X ∧ β ≤ P.objective X.N X.s ∧ ∀ j F, -ω ≤ P.margin U X j F

private theorem loss {x y t : ℝ} (ht : 0 ≤ t) (hx : |x| ≤ M) (hy : |y| ≤ M) :
    x - 2*t*M ≤ (1-t)*x + t*y := by
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hx).2 ht,
    mul_le_mul_of_nonneg_left (abs_le.mp hy).1 ht]

namespace Data

variable (h : P.Data σ) (hm : P.M ≤ M)
include h

theorem value_bound (U : Finset E) : |P.value σ U| ≤ P.M := by
  have hc := (h.center_interior U).feasible
  rw [abs_le]
  refine ⟨(abs_le.mp (hc.explicit.objective_bound h.eps_le (fun e => (h.prizes e).2))).1.trans
    (P.objective_le_value hc), csSup_le ⟨_,_,hc,rfl⟩ ?_⟩
  rintro _ ⟨X,hx,rfl⟩
  exact (abs_le.mp (hx.explicit.objective_bound h.eps_le (fun e => (h.prizes e).2))).2

include hm

/-- A relaxed feasible point returned by the separation oracle can be repaired by
mixing with the center, putting weight ω/(1+ω) on the center. -/
theorem accepted (hν : 0 < ν) (hy : P.Accepted σ U β (ν/(32*M))) :
    β - ν/16 ≤ P.value σ U := by
  obtain ⟨X, hx, hβ, he⟩ := hy
  have hm₁ : 1 ≤ M := one_le_M.trans hm
  have hm₀ : 0 < M := by linarith
  let ω := ν/(32*M)
  let t := ω/(1+ω)
  have hω : 0 < ω := by unfold ω; positivity
  have ht : 0 ≤ t := by unfold t; positivity
  have hw : Weights (1-t) t :=
    ⟨sub_nonneg.mpr (by unfold t; rw [div_le_iff₀ (by positivity)]; linarith), ht, by ring⟩
  have hi := h.center_interior U
  have hc := hi.feasible
  have hf : P.Feasible σ U (mix (1-t) t X (P.center σ U)) := by
    apply (hw.explicit hx hc.explicit).feasible
    intro j F hF
    have h1 : 1 ≤ P.margin U (P.center σ U) j F := by
      unfold margin
      linarith only [h.ball_entropy hi.slice hi.close j hF]
    apply le_trans _ (hw.margin hx hc.explicit j F)
    apply le_trans _ (hw.le (he j F) h1)
    change 0 ≤ (1-t)*(-ω) + t * 1
    unfold t
    field_simp
    linarith
  have hL := loss ht ((hx.objective_bound h.eps_le (fun e => (h.prizes e).2)).trans hm)
    ((hc.explicit.objective_bound h.eps_le (fun e => (h.prizes e).2)).trans hm)
  have hcost : 2*t*M ≤ ν/16 := by
    have ht' : t ≤ ω := by
      unfold t
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    calc
      _ ≤ 2*ω*M := by gcongr
      _ = _ := by unfold ω; field_simp; norm_num
  apply le_trans _ (P.objective_le_value hf)
  rw [mix_objective]
  linarith only [hβ, hcost, hL]

/-- If the optimum exceeds the threshold by at least ν/8 at a feasible X,
the exact threshold set contains the indicated ball. -/
theorem ball (hν : 0 < ν) (hu : ν < 1) (hx : P.Feasible σ U X)
    (hβ : β + ν/8 ≤ P.objective X.N X.s) :
    P.ThresholdBall σ U β (ν/(16*M) * P.radius) := by
  have hm₁ : 1 ≤ M := one_le_M.trans hm
  have hm₀ : 0 < M := by linarith
  let t := ν/(16*M)
  have ht : 0 < t := by unfold t; positivity
  have hw : Weights (1-t) t :=
    ⟨sub_nonneg.mpr (by unfold t; rw [div_le_iff₀ (by positivity)]; linarith), ht.le, by ring⟩
  refine ⟨mix (1-t) t X (P.center σ U), hx.slice.mix (h.center_slice U) hw.total, ?_⟩
  intro Z hz hc
  obtain ⟨Y, hy, hc', rfl⟩ := unmix ht hw.total hx.slice hz hc
  have hf := (show P.Interior σ U Y from ⟨h, hy, hc'⟩).feasible
  refine ⟨hw.feasible hx hf, ?_⟩
  rw [mix_objective]
  apply le_trans _ (loss ht.le
    ((hx.explicit.objective_bound h.eps_le (fun e => (h.prizes e).2)).trans hm)
    ((hf.explicit.objective_bound h.eps_le (fun e => (h.prizes e).2)).trans hm))
  rw [show 2*t*M = ν/8 by unfold t; field_simp; norm_num]
  linarith

/-- Taking a supremum avoids any need to assume that an optimizer was returned. -/
theorem excluded (hν : 0 < ν) (hu : ν < 1)
    (he : ¬P.ThresholdBall σ U β (ν/(16*M) * P.radius)) : P.value σ U ≤ β + ν/8 := by
  refine csSup_le ⟨_,_,(h.center_interior U).feasible,rfl⟩ ?_
  rintro _ ⟨X,hx,rfl⟩
  exact le_of_not_ge (fun hb => he (h.ball hm hν hu hx hb))

end Data

end ThinTrees.Midpoint.Program
