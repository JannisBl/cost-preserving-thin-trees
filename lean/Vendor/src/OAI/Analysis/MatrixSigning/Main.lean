-- Adapted for this Lean toolchain and module system. See Vendor/README.md.
module

public import Mathlib
public import OAI.Analysis.MatrixSigning.Arithmetic.BinaryMultiplySemantics
public import OAI.Analysis.MatrixSigning.Machines.BinaryExpressionEvaluator
public import OAI.Analysis.MatrixSigning.Arithmetic.RationalAddPorts
public import OAI.Analysis.MatrixSigning.Arithmetic.RationalSubtractPorts
public import OAI.Analysis.MatrixSigning.Arithmetic.RationalSignPorts
public import OAI.Analysis.MatrixSigning.Machines.BinaryFloorBridge
public import OAI.Analysis.MatrixSigning.Matrices.PivotHistoryBounds
public import OAI.Analysis.MatrixSigning.Matrices.SavedPivotStack
public import OAI.Analysis.MatrixSigning.Potential.EnsembleForcesNegative
public import OAI.Analysis.MatrixSigning.Complexity.PolynomialCoordinates
public import OAI.Analysis.MatrixSigning.Complexity.PolynomialRoundedStep
public import OAI.Analysis.MatrixSigning.Complexity.PolynomialCurvature
public import OAI.Analysis.MatrixSigning.Complexity.PolynomialMatrixSum
public import OAI.Analysis.MatrixSigning.Complexity.PolynomialVariance
public import OAI.Analysis.MatrixSigning.Complexity.PolynomialOriginalFields
public import OAI.Analysis.MatrixSigning.Realization.OriginalMachine
public import OAI.Analysis.MatrixSigning.Complexity.PolynomialOriginalOutput

@[expose] public section

namespace OAI

section

namespace CurrentKS
open Realization

theorem originalMachine_polynomial : ∃ C degree : ℕ,0<C ∧ ∀ x,Admissible x →
    originalMachineTicks x≤C*(x.length+1)^degree := by
  have h := runsPoly_originalSigning (fun x : {x : Input // Admissible x} => x.val)
    (isPoly_self (fun x : {x : Input // Admissible x} => x.val.length)) (fun x => x.property)
  obtain ⟨p,hp⟩ := h.cost
  refine ⟨p.coefficient+1,p.degree,Nat.succ_pos _,?_⟩
  intro x hx
  exact ((hp ⟨x,hx⟩).trans (p.eval_le_input_polynomial x.length)).trans
    (Nat.mul_le_mul_right _ (Nat.le_succ p.coefficient))

theorem deterministic_rank_one_signing : DeterministicRankOneSigning :=
  deterministic_of_original_cost originalMachine_polynomial

end CurrentKS

end

end OAI
