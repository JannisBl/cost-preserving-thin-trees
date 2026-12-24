module

public import ThinTrees.ExecFrame
public import OAI.Optimization.LinearProgramming.Optimization

@[expose] public section

/-! # Unconditional precision machine for the frame lemma -/

namespace ThinTrees.ExecFrame

/-- A single deterministic polynomial-time machine constructs the frame
to every requested precision. No signing or spanner theorem is needed. -/
theorem machine : ∃ algorithm : Input → Output,
    Runtime.RunsInPolyTime encInput encOutput algorithm ∧ Specification algorithm := by
  obtain ⟨P⟩ := DenseLP.machine_of_optimization
    OAI.Optimization.LinearProgramming.strongly_polynomial_optimization
  exact ⟨run P,frame P⟩

end ThinTrees.ExecFrame
