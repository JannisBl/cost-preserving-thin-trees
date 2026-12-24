module

public import ThinTrees.FramePrecision
public import ThinTrees.RationalForm

@[expose] public section

/-! # Rational elimination in the block of original vertices -/

noncomputable section
namespace ThinTrees.Frame
open Matrix Elimination

variable {n m : ℕ}

theorem rational_block (G : Graph (n+1) m) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hr : IsRationalMatrix M) :
    ∃ W : Matrix (Fin n) (Fin n) ℝ, IsUnit W ∧ W * M * Wᵀ = 1 ∧
      ∀ e i, Radical ((W *ᵥ edge G ℝ e) i) := by
  unfold IsRationalMatrix RationalValue at hr
  choose f hf using hr
  let A := Matrix.of f
  have he : M = castM A := by ext i j; exact hf i j
  have hp : A.PosDef := pos _ (he ▸ hM)
  obtain ⟨hid,_⟩ := whitening_eq hp
  rw [← he] at hid
  refine ⟨whitening A,?_,hid,?_⟩
  · exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left
      (show IsUnit (whitening A * M * (whitening A)ᵀ) by rw [hid]; exact isUnit_one))
  intro e i
  have hd : 0 < (pivot A i:ℝ) := by exact_mod_cast pivot_pos A hp i
  refine ⟨Elimination.row A i ⬝ᵥ edge G ℚ e,(pivot A i)⁻¹,by rw [Rat.cast_inv]; positivity,?_⟩
  have hcast : ((Elimination.row A i ⬝ᵥ edge G ℚ e : ℚ) : ℝ) =
      (castM (factor A) *ᵥ edge G ℝ e) i := by
    simp only [castM,factor,mulVec,dotProduct,Rat.cast_sum,Rat.cast_mul,
      cast_edge,Matrix.map_apply,of_apply]
  rw [whitening,← mulVec_mulVec,mulVec_diagonal,hcast,Rat.cast_inv, Real.sqrt_inv, mul_comm]

end ThinTrees.Frame
