module

public import ThinTrees.DenseDemandRows
public import ThinTrees.DenseBasic

@[expose] public section
/-! A failed feasibility test on the returned rational vector is conclusive.
Indeed, feasibility over the reals would force the optimizer to succeed.
The decision only needs rational arithmetic. -/

noncomputable section
namespace ThinTrees.Site.Demand.Table
open Matrix
open scoped Classical

variable {V R : Type} [Fintype V] [Fintype R] {f : ℕ → ℕ} (T : Table V R)
  (S : DenseLP.Solver f)

def candidate : V → ℚ := S.basic T.matrix T.bounds T.prices

def attempt : Option (V → ℚ) :=
  if T.matrix *ᵥ T.candidate S ≤ T.bounds then some (T.candidate S) else none

omit [Fintype R] in
theorem accepts (z : V → ℚ) : T.matrix *ᵥ z ≤ T.bounds ↔ T.Fits (DenseLP.cast z) := by
  rw [← T.feasible_iff]
  unfold DenseLP.Feasible
  apply forall_congr'
  intro i
  simp only [mulVec,dotProduct,DenseLP.cast,← Rat.cast_mul,← Rat.cast_sum,Rat.cast_le]

theorem candidate_spec (h : ∃ y, T.Fits y) :
    T.Fits (DenseLP.cast (T.candidate S)) ∧
      (∀ y, T.Fits y → (T.value (T.candidate S):ℝ) ≤ T.objective y) ∧
        T.Basic (T.candidate S) := by
  obtain ⟨y,hy⟩ := h
  obtain ⟨hf,ho,sel,_,hd,he⟩ := S.basic_spec T.matrix T.bounds T.prices
    ⟨y,(T.feasible_iff _).mpr hy⟩ (fun x h => ((T.feasible_iff _).mp h).1)
    (fun j => by unfold prices; positivity)
  refine ⟨(T.feasible_iff _).mp hf,?_,T.read_basis _ sel hd he⟩
  intro x hx
  rw [T.cast,← T.prices_eq,← T.prices_eq]
  exact ho x ((T.feasible_iff _).mpr hx)

theorem attempt_spec :
    match T.attempt S with
    | none => ∀ y, ¬ T.Fits y
    | some x => T.Fits (fun v => (x v:ℝ)) ∧
        ∀ y, T.Fits y → (T.value x:ℝ) ≤ T.objective y := by
  unfold attempt
  by_cases h : T.matrix *ᵥ T.candidate S ≤ T.bounds
  · rw [ite_eq_left h]
    have ha := (T.accepts _).mp h
    exact ⟨ha,(T.candidate_spec S ⟨_,ha⟩).2.1⟩
  · rw [ite_eq_right h]
    exact fun y hy => h ((T.accepts _).mpr (T.candidate_spec S ⟨y,hy⟩).1)

theorem attempt_basic {x : V → ℚ} (h : T.attempt S = some x) : T.Basic x := by
  unfold attempt at h
  split at h
  · rename_i ha
    cases h
    exact (T.candidate_spec S ⟨_,(T.accepts _).mp ha⟩).2.2
  · contradiction

end ThinTrees.Site.Demand.Table

namespace ThinTrees.DenseLP
open Site.Demand

def Solver.deletion {f : ℕ → ℕ} (S : Solver f) : Table.BasicSolver where
  run T := T.attempt S
  spec T := T.attempt_spec S
  basic T _ h := T.attempt_basic S h

end ThinTrees.DenseLP
