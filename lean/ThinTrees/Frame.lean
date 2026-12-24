module

public import ThinTrees.FrameIteration
public import ThinTrees.FramePartition

@[expose] public section

/-!
# Lemma 2.2, the quotient frame (`lem:frame`)

Use LDLᵀ and the positive inverse square roots of the pivots to whiten
the weighted form. The squared Euclidean lengths become the leverage
scores controlled by the rational rescaling loop in FrameIteration.
-/

noncomputable section
namespace ThinTrees.Frame
open Matrix Finset

variable {n m b : ℕ} {G : Graph (n+1) m}

/-- A common change of coordinates. -/
theorem whiten {M : Matrix (Fin n) (Fin n) ℝ} (h : M.PosDef) :
    ∃ W : Matrix (Fin n) (Fin n) ℝ, IsUnit W ∧ W * M * Wᵀ = 1 ∧ Wᵀ * W = M⁻¹ := by
  let L := LDL.lowerInv h
  let d := LDL.diagEntries h
  let D := diagonal fun i ↦ (Real.sqrt (d i))⁻¹
  have hd : diagonal d = L * M * Lᵀ := by
    simpa only [LDL.diag, L, d, conjTranspose_eq_transpose_of_trivial] using LDL.diag_eq_lowerInv_conj h
  have hpos : (diagonal d).PosDef := by
    rw [hd, ← conjTranspose_eq_transpose_of_trivial]
    exact h.mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit (isUnit_of_invertible L))
  have hp : ∀ i, 0 < d i := posDef_diagonal_iff.mp hpos
  let W := D * L
  have he : W * M * Wᵀ = 1 := by
    unfold W
    rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc D L M,
      Matrix.mul_assoc D (L * M), ← hd]
    unfold D
    rw [diagonal_transpose, diagonal_mul_diagonal, diagonal_mul_diagonal]
    refine (congrArg diagonal (funext fun i ↦ ?_)).trans diagonal_one
    change (Real.sqrt (d i))⁻¹ * d i * (Real.sqrt (d i))⁻¹ = 1
    have hs := Real.sqrt_pos.mpr (hp i)
    field_simp
    exact (Real.sq_sqrt (hp i).le).symm
  have hu : IsUnit W :=
    isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left (show IsUnit (W * M * Wᵀ) by rw [he]; exact isUnit_one))
  refine ⟨W, hu, he, (inv_eq_right_inv ?_).symm⟩
  apply hu.mul_right_inj.mp
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, he, Matrix.one_mul, Matrix.mul_one]

def vectors (G : Graph (n+1) m) (w : EdgeVec m) (W : Matrix (Fin n) (Fin n) ℝ)
    (e : Fin m) := Real.sqrt (w e) • (W *ᵥ edge G ℝ e)

/-- Quadratic identity evaluated on an arbitrary vector. -/
lemma eval_identity {I E : Type*} [Fintype I] [DecidableEq I] [Fintype E]
    {u : E → I → ℝ} (hu : ∑ e, vecMulVec (u e) (u e) = 1) (y : I → ℝ) :
    ∑ e, (u e ⬝ᵥ y)^2 = y ⬝ᵥ y := by
  have he := congrArg (fun M : Matrix I I ℝ ↦ y ⬝ᵥ M *ᵥ y) hu
  simp only [sum_mulVec, dotProduct_sum, one_mulVec] at he
  refine Eq.trans (sum_congr rfl ?_) he
  intro e _
  rw [vecMulVec_mulVec]
  change (u e ⬝ᵥ y)^2 = y ⬝ᵥ (fun i ↦ u e i * (u e ⬝ᵥ y))
  simp [dotProduct, Finset.mul_sum, sq, mul_comm, mul_left_comm]

/-- The weighted columns give a Parseval frame after whitening. -/
theorem frame_matrix {w : EdgeVec m} (hw : ∀ e, 0 < w e) {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W * S G w * Wᵀ = 1) :
    ∑ e, vecMulVec (vectors G w W e) (vectors G w W e) = 1 := by
  rw [S, form, Matrix.mul_sum, Matrix.sum_mul] at hW
  refine Eq.trans (sum_congr rfl ?_) hW
  intro e _
  rw [vectors, smul_vecMulVec, vecMulVec_smul, smul_smul, Real.mul_self_sqrt (hw e).le,
    Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec, vecMulVec_mul, vecMul_transpose]

theorem vector_length {w : EdgeVec m} (hw : ∀ e, 0 < w e) {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : Wᵀ * W = (S G w)⁻¹) (e : Fin m) :
    vectors G w W e ⬝ᵥ vectors G w W e = leverage G w e := by
  rw [vectors, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Real.mul_self_sqrt (hw e).le, leverage, ← hW, ← mulVec_mulVec,
    dotProduct_mulVec (edge G ℝ e), vecMul_transpose]

/-- Lemma 2.2. All three conclusions hold for the same vectors. The ground
vertex is 0 and the ambient dimension is n = p−1. The dot product of a
vector with itself denotes its squared Euclidean norm. -/
theorem frame (h : Packed G b) (hb : 1 ≤ b) :
    ∃ u : Fin m → Fin n → ℝ,
      (∑ e, vecMulVec (u e) (u e) = 1) ∧
      (∀ e, u e ⬝ᵥ u e ≤ (1 + 1 / (b:ℝ)) / b) ∧ InternalRank G u := by
  obtain ⟨hw, hs, _⟩ := weights_spec h hb
  obtain ⟨W, _, hW, hW'⟩ := whiten (positive h hb hw)
  refine ⟨vectors G (lift (weights G b)) W, frame_matrix hw hW, fun e ↦ ?_, ?_⟩
  · rw [vector_length hw hW']
    exact hs e
  · exact partition_rank G W (fun e ↦ Real.sqrt (lift (weights G b) e))

end ThinTrees.Frame
