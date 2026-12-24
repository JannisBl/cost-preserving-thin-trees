module

public import ThinTrees.ThresholdCoordinates

@[expose] public section

/-! # Pulling an affine separation test back to a rational normal

A rational evaluator on the chart supplies the necessary coefficients
with one evaluation at zero and one per coordinate vector. The sign is
chosen so that a point with a strictly larger test value is on the
negative side of the central cut.
-/

noncomputable section
namespace ThinTrees.Midpoint.Program.Chart
open Finset

variable {L : Type}

def cast (x : L → ℚ) : L → ℝ := fun i => (x i:ℝ)

@[simp] lemma cast_zero : cast (0 : L → ℚ) = 0 := by funext i; simp [cast]

@[simp] lemma cast_single [DecidableEq L] (i : L) :
    cast (Pi.single i 1) = Pi.single i 1 := by
  funext j
  by_cases h : j = i <;> simp [cast,h]

def outward [DecidableEq L] (H : (L → ℚ) → ℚ) (i : L) := H 0 - H (Pi.single i 1)

lemma outward_bits [DecidableEq L] {H : (L → ℚ) → ℚ} {b : ℕ}
    (h₀ : Optimization.Bits b (H 0)) (h : ∀ i, Optimization.Bits b (H (Pi.single i 1)))
    (i : L) : Optimization.Bits (b+b+1) (outward H i) := h₀.sub (h i)

lemma outward_work [DecidableEq L] {H : (L → ℚ) → ℚ} {b : ℕ} {R : ℚ → Prop}
    (h₀ : Optimization.Work R b (H 0)) (h : ∀ i, Optimization.Work R b (H (Pi.single i 1)))
    (i : L) : Optimization.Work R (b+b+1) (outward H i) := h₀.sub (h i)

theorem affine_dot [Fintype L] [DecidableEq L] (f : (L → ℝ) → ℝ)
    (hf : ∀ u v a b, a+b=1 → f (a • u + b • v) = a*f u + b*f v) (w : L → ℝ) :
    (fun i => f 0 - f (Pi.single i 1)) ⬝ᵥ w = f 0 - f w := by
  let φ : (L → ℝ) →ₗ[ℝ] ℝ :=
    { toFun x := f 0 - f x
      map_add' := by
        intro x y
        have h₁ := hf x y (1/2) (1/2) (by norm_num)
        have h₂ := hf (x+y) 0 (1/2) (1/2) (by norm_num)
        rw [smul_zero,add_zero,smul_add] at h₂
        linarith only [h₁,h₂]
      map_smul' := by
        intro a x
        have h := hf x 0 a (1-a) (by ring)
        rw [smul_zero,add_zero] at h
        simp only [RingHom.id_apply,smul_eq_mul,h]
        ring }
  have he : ∑ i, w i • Pi.single i (1:ℝ) = w := by
    funext i
    simp [Pi.single_apply,mul_ite]
  calc
    _ = ∑ i, φ (w i • Pi.single i (1:ℝ)) := by
      refine sum_congr rfl fun i _ => ?_
      rw [map_smul,smul_eq_mul,mul_comm]
      rfl
    _ = _ := by rw [← map_sum,he]; rfl

variable {E G D : Type} [Fintype E] [Fintype G] [Fintype D]
    [DecidableEq E] [DecidableEq (K E G D)]
    (P : Program (E × Bool) E G D) (σ : E → ℝ) (U : Finset E)
    {F : Point (E × Bool) E G D → ℝ} {H : (K E G D → ℚ) → ℚ}

theorem outward_value (hF : AffineTest F)
    (hH : ∀ x, (H x:ℝ) = F (decode P σ U (cast x)))
    (v w : K E G D → ℝ) :
    cast (outward H) ⬝ᵥ (w - v) = F (decode P σ U v) - F (decode P σ U w) := by
  let f := fun y => F (decode P σ U y)
  have hf : ∀ u v a b, a+b=1 → f (a • u + b • v) = a*f u + b*f v := by
    intro u v a b hab
    unfold f
    rw [decode_mix _ _ _ _ _ hab,hF _ _ _ _ hab]
  have he : cast (outward H) = (fun i => f 0 - f (Pi.single i 1)) := by
    funext i
    change ((H 0 - H (Pi.single i 1) : ℚ) : ℝ) = _
    rw [Rat.cast_sub,hH,hH,cast_zero,cast_single]
  rw [he,dotProduct_sub,affine_dot f hf,affine_dot f hf]
  unfold f
  ring

theorem outward_strict (hF : AffineTest F)
    (hH : ∀ x, (H x:ℝ) = F (decode P σ U (cast x)))
    (x : K E G D → ℚ) (w : K E G D → ℝ)
    (h : F (decode P σ U (cast x)) < F (decode P σ U w)) :
    cast (outward H) ⬝ᵥ (w - cast x) < 0 := by
  rw [outward_value P σ U hF hH]
  exact sub_neg.mpr h

end ThinTrees.Midpoint.Program.Chart
