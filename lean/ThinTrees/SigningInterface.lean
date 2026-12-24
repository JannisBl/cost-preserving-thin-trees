module

public import ThinTrees.SigningTime
public import ThinTrees.EJInput

@[expose] public section

/-! # The algorithmic use of the rank-one signing theorem

A fixed oracle receives only rational matrices. The bound on the
variance is quantified after its output, so an implementation does
not need a real parameter. The light-spanner theorem is used only
in the proof, with no calls in the algorithm.
-/

namespace ThinTrees.Discrepancy
open Matrix Finset RankOneSigning

structure MatrixSigning where
  run (E D : Type) [Fintype E] [Fintype D] : (E → Matrix D D ℚ) → E → Bool
  correct (E D : Type) [Fintype E] [Fintype D] (H : E → Matrix D D ℚ) :
    (∀ e, (H e).IsSymm) → (∀ e, (H e).rank ≤ 1) →
    ∀ σ : ℝ, 0 ≤ σ →
    (∀ y, y ⬝ᵥ (∑ e, asReal (H e) * asReal (H e)) *ᵥ y ≤ σ * (y ⬝ᵥ y)) →
    ∀ y, |y ⬝ᵥ (∑ e, (if run E D H e then (1 : ℝ) else -1) • asReal (H e)) *ᵥ y| ≤
      40 * Real.sqrt σ * (y ⬝ᵥ y)

namespace MatrixSigning
variable (a : MatrixSigning)

theorem signing (a : MatrixSigning) : RankOneSigning :=
  fun E D _ _ H hs hr σ hn hv => ⟨a.run E D H,a.correct E D H hs hr σ hn hv⟩

def signer (E D : Type) [Fintype E] [Fintype D] : Signer E D where
  run q := univ.filter (fun e => a.run E D (fun i => vecMulVec (q i) (q i)) e)
  spec q σ hv := by
    let H (e : E) := vecMulVec (q e) (q e)
    let v := realVec q
    have hs (e) : (H e).IsSymm := Matrix.IsSymm.ext fun _ _ => mul_comm _ _
    have hr (e) : (H e).rank ≤ 1 := Matrix.rank_vecMulVec_le _ _
    have hc (e) : asReal (H e) = vecMulVec (v e) (v e) := outer_cast _
    have hvar (y) : y ⬝ᵥ (∑ e, asReal (H e) * asReal (H e)) *ᵥ y ≤ σ * (y ⬝ᵥ y) := by
      simp only [hc,outer_square,Matrix.sum_mulVec,dotProduct_sum,Matrix.smul_mulVec,
        dotProduct_smul,smul_eq_mul,outer_form]
      exact hv.2 y
    intro y
    have he :
        y ⬝ᵥ (∑ e, (if a.run E D H e then (1 : ℝ) else -1) • asReal (H e)) *ᵥ y =
          2 * (∑ e ∈ univ.filter (fun e => a.run E D H e), (v e ⬝ᵥ y)^2) -
            ∑ e, (v e ⬝ᵥ y)^2 := by
      rw [Matrix.sum_mulVec,dotProduct_sum,sum_filter,Finset.mul_sum,← sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [hc,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,outer_form]
      cases a.run E D H e <;> simp
      ring
    have h := a.correct E D H hs hr σ hv.1 hvar y
    rw [he] at h
    exact h

end MatrixSigning
end ThinTrees.Discrepancy
