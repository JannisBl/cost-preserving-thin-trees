module

public import ThinTrees.ExecAuxiliary
public import ThinTrees.ExecPreserve
public import ThinTrees.ExecFace
public import ThinTrees.ExecSites
public import ThinTrees.ExecLimit

@[expose] public section

/-! # Deterministic algorithms for Sections 1 to 3

Fix the two verified numerical and cut solvers once. The machines
work uniformly over graph sizes, bit lengths and precision parameters.
Signing is used only in the face machine. The spanner bound enters
only in the analysis of the prize machine. -/

namespace ThinTrees.Runtime
open Turing.MultiTapeTM CostLP.IntegerCut.EK Marginal

variable (P : DenseLP.Machine) (U : UniformProgram) (S : Discrepancy.PolySigning)

def buildForm := ExecSites.generate U (Attempt.run P)

theorem buildForm_spec : Auxiliary.Spec (buildForm P U) := by
  intro n m t G z hz hn T
  exact ExecSites.generate_spec U (Attempt.good P) hz hn T

theorem buildForm_time : ComputableInPolyTime (buildForm P U)
    Auxiliary.encBuilder (encSilentOption ExecSites.encSigned) :=
  ExecSites.generate_time U (Attempt.run_time P)

def faceTree := Outer.run U (Preserve.next (Auxiliary.attempt P U S (buildForm P U)))

theorem faceTree_spec :
    ∃ Cf : ℝ, 0 < Cf ∧ RunsInPolyTime encPoint encBits (faceTree P U S) ∧
      Reduction.FaceCorrect Cf (faceTree P U S) := by
  obtain ⟨K,hK,hg⟩ := Auxiliary.progress P U S (buildForm P U) (buildForm_spec P U)
    (ExecAuxiliary.large P U)
  exact Outer.face U _ hK (by norm_num : (0:ℝ) ≤ 2300+205) (Preserve.good hg)
    (Preserve.fast (Auxiliary.attempt_time P U S _ (buildForm_time P U)))

theorem end_to_end (ls : LightSpanner) :
    ∃ (Cf : ℝ) (Λ : ℕ), 0 < Cf ∧ 1 ≤ Λ ∧
      ExecPrize.Guarantees U P Cf Λ (faceTree P U S) ∧ ExecPrize.Conclusions Cf Λ := by
  obtain ⟨Cf,hCf,ht,hf⟩ := faceTree_spec P U S
  obtain ⟨Λ,hΛ,h⟩ := ExecPrize.joint U P ls
  have hg := h hCf hf ht
  exact ⟨Cf,Λ,hCf,hΛ,hg,hg.real_results hCf⟩

end ThinTrees.Runtime
