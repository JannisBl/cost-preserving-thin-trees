module

public import ThinTrees.FormPotential

@[expose] public section

/-! # The two derivatives of the trace exponential

We derive the integral formula by differentiating the two scalar exponential
series along the segment in the integration variable. This handles the
noncommuting perturbation without differentiating eigenvectors.
-/

noncomputable section
namespace ThinTrees.Form

open Matrix NormedSpace Filter
open scoped Matrix.Norms.Operator Topology

section Duhamel

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormedAlgebra ℚ A] [CompleteSpace A]

private theorem difference (X G : A) (h : ℝ) :
    exp (X + h • G) - exp X =
      h • ∫ v in (0:ℝ)..1, exp ((1-v) • X) * G * exp (v • (X + h • G)) := by
  let B := X + h • G
  let f := fun v : ℝ => exp ((1-v) • X) * exp (v • B)
  let u := fun v : ℝ => exp ((1-v) • X) * G * exp (v • B)
  have hf (v : ℝ) : HasDerivAt f (h • u v) v := by
    have hl := (hasDerivAt_exp_smul_const X (1-v)).scomp v ((hasDerivAt_id' v).const_sub 1)
    have hr := hasDerivAt_exp_smul_const' B v
    convert hl.mul hr using 1
    · rfl
    simp only [u, B, Function.comp_apply, neg_one_smul, neg_mul, add_mul, mul_add, smul_mul_assoc,
      mul_smul_comm, mul_assoc]
    abel
  have hu : Continuous u := by
    unfold u
    exact ((exp_continuous.comp (by fun_prop : Continuous (fun v : ℝ => (1-v) • X))).mul
      continuous_const).mul (exp_continuous.comp (by fun_prop : Continuous (fun v : ℝ => v • B)))
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (f := f)
    (f' := fun v => h • u v) (fun v _ => hf v) ((continuous_const.smul hu).intervalIntegrable _ _)
  rw [intervalIntegral.integral_smul] at hh
  simpa only [f, B, u, sub_self, zero_smul, one_smul, exp_zero, sub_zero, one_mul,
    mul_one] using hh.symm

theorem exp_derivative (H G : A) (s : ℝ) :
    HasDerivAt (fun t : ℝ => exp (H + t • G))
      (∫ v in (0:ℝ)..1, exp ((1-v) • (H + s • G)) * G * exp (v • (H + s • G))) s := by
  let X := H + s • G
  let f := fun h v : ℝ => exp ((1-v) • X) * G * exp (v • (X + h • G))
  have hf : Continuous (Function.uncurry f) := by
    unfold f Function.uncurry
    exact ((exp_continuous.comp (by fun_prop :
      Continuous (fun p : ℝ × ℝ => (1-p.2) • X))).mul continuous_const).mul
      (exp_continuous.comp (by fun_prop :
        Continuous (fun p : ℝ × ℝ => p.2 • (X + p.1 • G))))
  have hc := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := MeasureTheory.volume) hf 0 1
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hz := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  simp only [f, zero_smul, add_zero] at hz
  refine hz.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  change h ≠ 0 at hh
  rw [add_smul, ← add_assoc]
  change _ = h⁻¹ • (exp (X + h • G) - exp X)
  rw [difference, inv_smul_smul₀ hh]

end Duhamel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def integrand (K G : Matrix ι ι ℝ) (v : ℝ) :=
  (exp ((1-v) • K) * G * exp (v • K) * G).trace

theorem integrand_continuous (K G : Matrix ι ι ℝ) : Continuous (integrand K G) := by
  have h₁ := exp_continuous.comp (by fun_prop : Continuous (fun v : ℝ => (1-v) • K))
  have h₂ := exp_continuous.comp (by fun_prop : Continuous (fun v : ℝ => v • K))
  exact (((h₁.mul continuous_const).mul h₂).mul continuous_const).matrix_trace

private theorem functional_derivative (L : Matrix ι ι ℝ →L[ℝ] ℝ) (H G : Matrix ι ι ℝ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => L (exp (H + t • G)))
      (∫ v in (0:ℝ)..1, L (exp ((1-v) • (H + s • G)) * G * exp (v • (H + s • G)))) s := by
  have h₁ := exp_continuous.comp (by fun_prop :
    Continuous (fun v : ℝ => (1-v) • (H + s • G)))
  have h₂ := exp_continuous.comp (by fun_prop :
    Continuous (fun v : ℝ => v • (H + s • G)))
  have h : Continuous (fun v : ℝ => exp ((1-v) • (H + s • G)) * G * exp (v • (H + s • G))) :=
    (h₁.mul continuous_const).mul h₂
  erw [L.intervalIntegral_comp_comm (μ := MeasureTheory.volume) (a := 0) (b := 1) (h.intervalIntegrable _ _)]
  exact L.hasFDerivAt.comp_hasDerivAt s (exp_derivative H G s)

theorem trace_derivative (H G : Matrix ι ι ℝ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => (exp (H + t • G)).trace) (exp (H + s • G) * G).trace s := by
  let L := (Matrix.traceLinearMap ι ℝ ℝ).toContinuousLinearMap
  have he (K : Matrix ι ι ℝ) (v : ℝ) :
      L (exp ((1-v) • K) * G * exp (v • K)) = (exp K * G).trace := by
    change (exp ((1-v) • K) * G * exp (v • K)).trace = _
    rw [Matrix.trace_mul_cycle, ← Matrix.exp_add_of_commute _ _
      (((Commute.refl K).smul_left v).smul_right (1-v)), ← add_smul, add_sub_cancel,
      one_smul]
  have hh := functional_derivative L H G s
  simp_rw [he, intervalIntegral.integral_const, sub_zero, one_smul] at hh
  exact hh

theorem trace_second_derivative (H G : Matrix ι ι ℝ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => (exp (H + t • G) * G).trace)
      (∫ v in (0:ℝ)..1, integrand (H + s • G) G v) s := by
  let L := ((Matrix.traceLinearMap ι ℝ ℝ).comp (LinearMap.mulRight ℝ G)).toContinuousLinearMap
  exact functional_derivative L H G s

end ThinTrees.Form
