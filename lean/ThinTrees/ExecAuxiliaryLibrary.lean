module

public import ThinTrees.ExecAuxiliary
public import OAI.Optimization.LinearProgramming.Optimization

@[expose] public section

/-! # A solver-independent statement of Lemma 2.1 -/

namespace ThinTrees.Runtime.ExecAuxiliary
open CostLP.IntegerCut.EK

/-- Neither the signing algorithm nor the spanner theorem is required
to construct the auxiliary form and the accompanying packing. -/
theorem auxiliary_form_with_libraries :
    ∃ (P : DenseLP.Machine) (U : UniformProgram),
      RunsInPolyTime ExecSites.encInput encOutput (output P U) ∧ Specification (output P U) := by
  obtain ⟨P⟩ := DenseLP.machine_of_optimization
    OAI.Optimization.LinearProgramming.strongly_polynomial_optimization
  obtain ⟨U⟩ := uniform
  exact ⟨P,U,auxiliary_form P U⟩

theorem machine : ∃ algorithm : ExecSites.Input → Output,
    RunsInPolyTime ExecSites.encInput encOutput algorithm ∧ Specification algorithm := by
  obtain ⟨P,U,h⟩ := auxiliary_form_with_libraries
  exact ⟨output P U,h⟩

end ThinTrees.Runtime.ExecAuxiliary
