module

public import ThinTrees.SigningInterface

@[expose] public section

/-! # A single signing function for all valid variance bounds

The existence hypothesis of the manuscript suffices for the mathematical
specification of a matrix oracle. This does not turn classical choice into
an efficient procedure. For the algorithmic use, the function is supplied
by the verified OpenAI matrix signing machine.
-/

namespace ThinTrees.Discrepancy
open Matrix Finset

private theorem simultaneous (ej : RankOneSigning)
    (E D : Type) [Fintype E] [Fintype D] (H : E → Matrix D D ℚ) :
    ∃ s : E → Bool, (∀ e, (H e).IsSymm) → (∀ e, (H e).rank ≤ 1) →
      ∀ σ : ℝ, 0 ≤ σ →
      (∀ y, y ⬝ᵥ (∑ e, asReal (H e) * asReal (H e)) *ᵥ y ≤ σ * (y ⬝ᵥ y)) →
      ∀ y, |y ⬝ᵥ (∑ e, (if s e then (1 : ℝ) else -1) • asReal (H e)) *ᵥ y| ≤
        40 * Real.sqrt σ * (y ⬝ᵥ y) := by
  classical
  let S := {σ : ℝ | 0 ≤ σ ∧
    ∀ y, y ⬝ᵥ (∑ e, asReal (H e) * asReal (H e)) *ᵥ y ≤ σ * (y ⬝ᵥ y)}
  by_cases hv : (∀ e, (H e).IsSymm) ∧ (∀ e, (H e).rank ≤ 1) ∧ S.Nonempty
  · have hb : BddBelow S := ⟨0,fun _ h => h.1⟩
    have hc : IsClosed S := by
      simp only [S,Set.ofPred_and,Set.ofPred_forall]
      exact isClosed_Ici.inter (isClosed_iInter fun y => isClosed_le continuous_const
        (continuous_id.mul continuous_const))
    have hs : sInf S ∈ S := hc.csInf_mem hv.2.2 hb
    obtain ⟨s,h⟩ := ej E D H hv.1 hv.2.1 _ hs.1 hs.2
    refine ⟨s,fun _ _ σ hn hu y => (h y).trans ?_⟩
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (csInf_le hb ⟨hn,hu⟩)) (by norm_num))
      (dot_nn y)
  exact ⟨fun _ => false,fun hs hr σ hn hu => (hv ⟨hs,hr,σ,hn,hu⟩).elim⟩

theorem RankOneSigning.matrix_iff : RankOneSigning ↔ Nonempty MatrixSigning := by
  constructor
  · intro ej
    exact ⟨⟨fun E D _ _ H => (simultaneous ej E D H).choose,
      fun E D _ _ H => (simultaneous ej E D H).choose_spec⟩⟩
  rintro ⟨a⟩
  exact a.signing

end ThinTrees.Discrepancy
