module

public import ThinTrees.ExecAuxiliaryOutput
public import ThinTrees.ExecFace

@[expose] public section

/-! # Lemma 2.1. Deterministic construction of the auxiliary form

Fix the cut and rational optimization algorithms. The threshold on t
is needed only in the proof. The machine and its time bound are uniform
over the graph, the point and the given packing. -/

namespace ThinTrees.Runtime.ExecAuxiliary
open Marginal Filter CostLP.IntegerCut.EK

variable (P : DenseLP.Machine) (U : UniformProgram)

def output := readout U (Attempt.run P)

def Specification (algorithm : ExecSites.Input → Output) : Prop :=
  ∀ᶠ t : ℕ in atTop, ∀ {n m : ℕ} {G : Graph (n+1) m} {z : QVector m},
    real z ∈ G.poly → ∀ T : Pack G (real z) t, Correct T (algorithm (point G z,Face.trees T))

theorem auxiliary_form :
    RunsInPolyTime ExecSites.encInput encOutput (output P U) ∧ Specification (output P U) := by
  refine ⟨runs_iff.mpr (readout_time U _ (Attempt.run_time P)),?_⟩
  unfold Specification
  filter_upwards [Refined.favorable] with t h
  intro n m G z hz T
  cases n with
  | zero => exact single U _ T hz h.gate.pos
  | succ n => exact positive U (Attempt.run P) (Attempt.good P) hz (Nat.succ_pos _) h T

/-- The same successful output supplies the data used by the signing
machine. The additional masks only record which trees were retained. -/
theorem large : ∀ᶠ t in atTop, Auxiliary.Large (ExecSites.generate U (Attempt.run P)) t := by
  have h := (auxiliary_form P U).2
  unfold Specification at h
  filter_upwards [h] with t ht
  intro n m G z hz hn T
  obtain ⟨A,v,C,W,hy,_,_,_,_,_,hl,_⟩ := ht hz T
  refine ⟨C,?_,hl⟩
  rw [← emits U (Attempt.run P) hz hn T]
  exact congrArg (fun y : Output => y.2.1) hy

end ThinTrees.Runtime.ExecAuxiliary
