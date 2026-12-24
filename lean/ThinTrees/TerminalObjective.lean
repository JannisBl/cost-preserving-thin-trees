module

public import ThinTrees.TerminalOptimize

@[expose] public section

/-! The objective and initial candidate for the grounded ellipsoid are
rational on every input produced by the reduction. -/

noncomputable section
namespace ThinTrees.Midpoint.SDP.Ellipsoid
open Matrix SmoothedSDP.Ellipsoid

variable {V E G D : Type} [Fintype V] [Fintype E] [DecidableEq V]
  (P : Program V E G D) (σ : E → ℝ)

def rational (u : ℝ) : ℚ := Function.invFun (fun q : ℚ => (q:ℝ)) u

theorem rational_eq {u : ℝ} {a : ℚ} (h : (a:ℝ) = u) : (rational u:ℝ) = u :=
  Function.invFun_eq ⟨a,h⟩

def prices : K V E → ℚ
  | .inl e => if σ e = 1 then rational (P.p e) else 0
  | .inr _ => 0

theorem prices_eq (p : E → ℚ) (hp : ∀ e, (p e:ℝ) = P.p e) (x : K V E → ℝ) :
    embed (prices P σ) ⬝ᵥ x = bill P.p (decode σ x).d := by
  simp only [dotProduct,Fintype.sum_sum_type,prices,embed,Rat.cast_zero,zero_mul,
    Finset.sum_const_zero,add_zero,bill,decode]
  refine Finset.sum_congr rfl fun e _ => ?_
  split
  · rw [rational_eq (hp e)]
  simp

def start (σ : E → ℝ) : K V E → ℚ
  | .inl e => (rationalCenter (V := V) σ).d e
  | .inr t => (rationalCenter (V := V) σ).α t

omit [Fintype E] in
theorem start_real : decode (V := V) σ (embed (start σ)) = center σ := by
  rw [← rationalCenter_eq]
  unfold RationalVariables.real decode
  congr 1 <;> funext i <;> split <;> simp_all [start,embed,rationalCenter]

variable [DecidableEq E]

def solution (o : Threshold.Oracle (K V E)) (B : ℕ) :=
  answer σ (minimize o (prices P σ) B (start σ))

theorem solution_spec (o : Threshold.Oracle (K V E)) (B : ℕ) (g : V)
    (hs : Setup P g) (p : E → ℚ) (hp : ∀ e, (p e:ℝ) = P.p e)
    (ho : ∀ x, match o x with
      | none => Primal P σ (decode σ (embed x))
      | some v => ∀ w, Primal P σ (decode σ w) → embed v ⬝ᵥ (w - embed x) < 0)
    (δ : ℚ) (hball : ∀ X, Primal P σ X →
      ∃ z : K V E → ℝ, z ⬝ᵥ z ≤ ((2:ℝ)^B)^2 ∧
        ∀ w, (w-z) ⬝ᵥ (w-z) ≤ (((2:ℝ)^B)⁻¹)^2 →
          Primal P σ (decode σ w) ∧ bill P.p (decode σ w).d ≤ bill P.p X.d + δ) :
    Primal P σ (solution P σ o B).real ∧
      ∀ X, Primal P σ X → bill P.p (solution P σ o B).real.d ≤ bill P.p X.d + δ := by
  have : Nonempty (K V E) := ⟨.inr (g,g,g)⟩
  have hstart : Primal P σ (decode σ (embed (start σ))) := by
    rw [start_real]
    exact hs.center σ
  obtain ⟨hmin,hopt⟩ := minimize_spec o (prices P σ) B (start σ)
    (fun w => Primal P σ (decode σ w)) hstart (by
      intro x
      specialize ho x
      cases hx : o x <;> rw [hx] at ho <;> exact ho)
  unfold solution
  rw [answer_real]
  refine ⟨hmin,fun X hx => ?_⟩
  obtain ⟨z,hz,h⟩ := hball X hx
  rw [← prices_eq P σ p hp]
  apply hopt _ z hz
  intro w hw
  rw [prices_eq P σ p hp]
  exact h w hw

end ThinTrees.Midpoint.SDP.Ellipsoid
