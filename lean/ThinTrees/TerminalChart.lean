module

public import ThinTrees.TerminalDKV
public import ThinTrees.ThresholdSearch

@[expose] public section

/-! The coordinates of the terminal program are the deletion vector
and the triangle multipliers. Fixed entries are restored by setting
them to zero at every queried center. -/

noncomputable section
namespace ThinTrees.Midpoint.SDP.Ellipsoid
open SmoothedSDP.Ellipsoid

abbrev K (V E : Type) := E ⊕ Triple V

variable {V E : Type} [DecidableEq V] (σ : E → ℝ)

def decode (x : K V E → ℝ) : Variables V E :=
  ⟨fun e => if σ e = 1 then x (.inl e) else 0,
   fun t => if Distinct t then x (.inr t) else 0⟩

def answer (x : K V E → ℚ) : RationalVariables V E :=
  ⟨fun e => if σ e = 1 then x (.inl e) else 0,
   fun t => if Distinct t then x (.inr t) else 0⟩

theorem answer_real (x : K V E → ℚ) : (answer σ x).real = decode σ (embed x) := by
  unfold answer RationalVariables.real decode
  congr 1 <;> funext i <;> split <;> simp_all [embed]

theorem decode_affine (x : K V E → ℝ) : Affine σ (decode σ x) := by
  constructor <;> intro i hi <;> simp [decode,hi]

end ThinTrees.Midpoint.SDP.Ellipsoid
