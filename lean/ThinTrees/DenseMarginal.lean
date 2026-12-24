module

public import ThinTrees.DenseBasic
public import ThinTrees.DenseMarginalRows

@[expose] public section

/-! # Basic marginal weights from the rational LP solver -/

noncomputable section
namespace ThinTrees.DenseLP
open Marginal MarginalRows

/-- The input has two rows per equation and a single sign row for each
label. The only entries that need more than one bit come from x. -/
theorem MarginalRows.dimensions {m : ℕ} (F : Finset (Label m)) (x : QVector m) :
    Fintype.card (Rows F) = (m + 1) * 2 + F.card ∧
    Fintype.card ↥F = F.card ∧
    (∀ i j, DenseLP.width (matrix F i j) ≤ 1) ∧
    (∀ i, DenseLP.width (rhs F x i) ≤ max (Marginal.bits x) 1) ∧
    (∀ j, DenseLP.width ((0 : ↥F → ℚ) j) ≤ 1) := by
  have neg (q : ℚ) : DenseLP.width (-q) = DenseLP.width q := by simp [DenseLP.width]
  refine ⟨by simp [Rows], Fintype.card_coe _, ?_, ?_, fun _ => by change DenseLP.width 0 ≤ 1; decide⟩
  · rintro (⟨r,d⟩|T) j <;> simp only [matrix,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr]
    · have h : DenseLP.width (entry r j.val) ≤ 1 := by
        cases r with
        | none => change DenseLP.width 1 ≤ 1; decide
        | some i => change DenseLP.width (if i ∈ j.val then 1 else 0) ≤ 1; split <;> decide
      split
      · rw [neg]; exact h
      · exact h
    · split <;> decide
  · rintro (⟨r,d⟩|T) <;> simp only [rhs,Sum.elim_inl,Sum.elim_inr]
    · have h : DenseLP.width (target x r) ≤ max (Marginal.bits x) 1 := by
        cases r with
        | none => exact (by decide : DenseLP.width 1 ≤ 1).trans (le_max_right _ _)
        | some i =>
          have hi : DenseLP.width (x i) ≤ Marginal.bits x :=
            Finset.le_sup (f := fun i => DenseLP.width (x i)) (Finset.mem_univ i)
          exact hi.trans (le_max_left _ _)
      split
      · rw [neg]; exact h
      · exact h
    · exact (by decide : DenseLP.width 0 ≤ 1).trans (le_max_right _ _)


/-- Use the zero objective, so every feasible point is optimal.
The basic solver fixes a unique solution to the tight rows, and we
keep its positive coordinates. -/
def Solver.marginal {f : ℕ → ℕ} (S : Solver f) : BasicLP where
  solve x F := output F (S.basic (matrix F) (rhs F x) 0)
  correct x F h := by
    obtain ⟨z,hz⟩ := h
    have hf := feasible_of_basic hz
    have hn : ∀ v, Feasible (matrix F) (rhs F x) v → ∀ T, 0 ≤ v T :=
      fun v hv => ((feasible F x v).mp hv).2
    have hc : ∀ T : ↥F, 0 ≤ (0 : ↥F → ℚ) T := fun _ => le_rfl
    have hs := S.basic_result (matrix F) (rhs F x) 0 hf hn hc
    exact MarginalRows.correct hs.1 hs.2.2

end ThinTrees.DenseLP
