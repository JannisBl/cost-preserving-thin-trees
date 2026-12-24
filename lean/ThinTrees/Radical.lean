module

public import ThinTrees.SquareRoot

@[expose] public section

/-! # Rational data for the coordinates sent to the signing routine -/

noncomputable section
namespace ThinTrees.Frame

def Radical (x : ℝ) : Prop := ∃ a r : ℚ, 0 ≤ (r:ℝ) ∧ x = (a:ℝ)*Real.sqrt r

theorem Radical.zero : Radical 0 := ⟨0,0,by simp,by simp⟩

theorem Radical.scaled {x : ℝ} (h : Radical x) : Radical ((Real.sqrt 2)⁻¹ * x) := by
  obtain ⟨a,r,hr,rfl⟩ := h
  refine ⟨a,r/2,by push_cast; positivity,?_⟩
  rw [Rat.cast_div, Rat.cast_ofNat,Real.sqrt_div hr]
  ring

def bitsFor (δ : ℝ) := Nat.clog 2 ⌈1/δ⌉₊

theorem bitsFor_spec {δ : ℝ} (hd : 0 < δ) : (1/2:ℝ)^bitsFor δ ≤ δ := by
  have hu : ⌈1/δ⌉₊ ≤ 2^bitsFor δ := Nat.le_pow_clog (by decide) _
  have h : 1/δ ≤ (2:ℝ)^bitsFor δ := (Nat.le_ceil _).trans (by exact_mod_cast hu)
  rw [one_div,inv_pow]
  field_simp at h ⊢
  linarith

theorem Radical.bisection {x δ : ℝ} (h : Radical x) (hx : x^2 ≤ 4) (hd : 0 < δ) :
    ∃ a r : ℚ, 0 ≤ (r:ℝ) ∧ x = (a:ℝ)*Real.sqrt r ∧
      |(coordinate a r (bitsFor δ) : ℝ) - x| ≤ δ := by
  obtain ⟨a,r,hr,rfl⟩ := h
  exact ⟨a,r,hr,rfl,(coordinate_error hr hx _).trans (bitsFor_spec hd)⟩

end ThinTrees.Frame
