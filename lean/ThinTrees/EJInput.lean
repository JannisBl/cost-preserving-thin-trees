module

public import ThinTrees.DiscrepancyApprox

@[expose] public section

/-!
# Rank-one signing for rational outer products

The matrix discrepancy estimate in §2 uses the verified constant 40 here.
We use its quadratic-form statement with an arbitrary upper bound on the
variance, and derive the vector form used after rational approximation.
-/

noncomputable section
namespace ThinTrees.Discrepancy

open Matrix Finset

def asReal {D : Type} (H : Matrix D D ℚ) : Matrix D D ℝ :=
  H.map (fun a => (a : ℝ))

/-- The rank-one signing guarantee at the OpenAI constant 40. The sign
`true` denotes +1 and `false` denotes −1. Here σ bounds the quadratic form
of the sum of the matrix squares on unit vectors. -/
def RankOneSigning : Prop :=
  ∀ (E D : Type) [Fintype E] [Fintype D] (H : E → Matrix D D ℚ),
    (∀ e, (H e).IsSymm) → (∀ e, (H e).rank ≤ 1) →
    ∀ σ : ℝ, 0 ≤ σ →
    (∀ y, y ⬝ᵥ (∑ e, asReal (H e) * asReal (H e)) *ᵥ y ≤ σ * (y ⬝ᵥ y)) →
    ∃ s : E → Bool, ∀ y,
      |y ⬝ᵥ (∑ e, (if s e then (1 : ℝ) else -1) • asReal (H e)) *ᵥ y| ≤
        40 * Real.sqrt σ * (y ⬝ᵥ y)

namespace RankOneSigning

variable {D : Type} [Fintype D]

omit [Fintype D] in
theorem outer_cast (q : D → ℚ) :
    asReal (vecMulVec q q) = vecMulVec (fun i => (q i : ℝ)) (fun i => (q i : ℝ)) := by
  ext i j
  simp [asReal, vecMulVec_apply]

theorem outer_square (v : D → ℝ) :
    vecMulVec v v * vecMulVec v v = (v ⬝ᵥ v) • vecMulVec v v := by
  rw [vecMulVec_mul_vecMulVec]
  ext i j
  simp only [vecMulVec_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem outer_form (v y : D → ℝ) :
    y ⬝ᵥ vecMulVec v v *ᵥ y = (v ⬝ᵥ y)^2 := by
  rw [vecMulVec_mulVec, dotProduct_smul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, dotProduct_comm y v, sq]

/-- Apply the matrix theorem to the rational outer products and retain
precisely the positively signed indices. -/
theorem ej (h : RankOneSigning) : EJ := by
  intro E D _ _ q σ hσ
  let H (e : E) := vecMulVec (q e) (q e)
  intro v hv
  have hs (e) : (H e).IsSymm := Matrix.IsSymm.ext fun _ _ => mul_comm _ _
  have hr (e) : (H e).rank ≤ 1 := Matrix.rank_vecMulVec_le _ _
  have hc (e) : asReal (H e) = vecMulVec (v e) (v e) := outer_cast _
  have hvar (y) : y ⬝ᵥ (∑ e, asReal (H e) * asReal (H e)) *ᵥ y ≤ σ * (y ⬝ᵥ y) := by
    simp only [hc, outer_square, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul, outer_form]
    exact hv y
  obtain ⟨s, hsign⟩ := h E D H hs hr σ hσ hvar
  refine ⟨univ.filter (fun e => s e), fun y => ?_⟩
  have he :
      y ⬝ᵥ (∑ e, (if s e then (1 : ℝ) else -1) • asReal (H e)) *ᵥ y =
        2 * (∑ e ∈ univ.filter (fun e => s e), (v e ⬝ᵥ y)^2) - ∑ e, (v e ⬝ᵥ y)^2 := by
    rw [Matrix.sum_mulVec, dotProduct_sum, sum_filter, Finset.mul_sum, ← sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hc, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, outer_form]
    cases s e <;> simp
    ring
  exact he ▸ hsign y

end RankOneSigning
end ThinTrees.Discrepancy
