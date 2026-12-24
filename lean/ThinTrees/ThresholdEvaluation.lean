module

public import ThinTrees.ThresholdController
public import ThinTrees.ThresholdPlane

@[expose] public section

/-! A local cut can be returned as a rational affine test in the
original coordinates. Evaluating it on the decoded origin and unit
vectors implements the outward gradient required by the controller. -/

noncomputable section
namespace ThinTrees.Threshold
open Matrix Midpoint Midpoint.Program
open scoped Classical

variable {E G D : Type} [DecidableEq E] [Fintype E] [Fintype G] [Fintype D]
  {P : Program (E × Bool) E G D} {σ : E → ℝ} {U : Finset E}

abbrev Tests (E G D : Type) :=
  ℚ → ℚ → (Chart.K E G D → ℚ) → Option ((Chart.K E G D → ℚ) → ℚ)

def directions (H : Tests E G D) : Procedure E G D :=
  fun β ω x => (H β ω x).map Chart.outward

/-- The single-center specification has no ellipsoid parameters. In the
second case, the rational function must evaluate the very same supporting
functional that certifies separation in the original coordinates. -/
def Local (P : Program (E × Bool) E G D) (σ : E → ℝ) (U : Finset E)
    (H : Tests E G D) : Prop :=
  ∀ β ω : ℚ, 0 < ω → ω < 1 → ∀ x : Chart.K E G D → ℚ,
    let X := Chart.decode P σ U (Chart.cast x)
    P.Slice σ U X → RationalBins X → P.Reply σ U β ω X →
    match H β ω x with
    | none => P.Explicit σ U X ∧ β ≤ P.objective X.N X.s ∧ ∀ j F, -(ω:ℝ) ≤ P.margin U X j F
    | some a => ∃ F, AffineTest F ∧
        (∀ y, (a y:ℝ) = F (Chart.decode P σ U (Chart.cast y))) ∧
        ∀ Y, P.Feasible σ U Y → β ≤ P.objective Y.N Y.s → F X < F Y

theorem Local.separates {H : Tests E G D} (h : Local P σ U H) :
    Separates P σ U (directions H) := by
  intro β ω hω hu x X hs hr hp
  have hh := h β ω hω hu x hs hr hp
  unfold directions
  cases he : H β ω x with
  | none => rw [he] at hh; exact hh
  | some a =>
    rw [he] at hh
    obtain ⟨F,hF,hcast,hstrict⟩ := hh
    intro w W hw hb
    exact Chart.outward_strict P σ U hF hcast x w (hstrict W hw hb)

end ThinTrees.Threshold
