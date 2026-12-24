module

public import ThinTrees.ExecAttemptValid
public import ThinTrees.ExecAttemptTime

@[expose] public section

/-! # A complete deterministic refinement trial -/

namespace ThinTrees.Runtime.Attempt
open Turing.MultiTapeTM ComputableInPolyTime
open ExecSites (Trial encTrial Report encReport)

theorem run_time (B : DenseLP.Machine) :
    ComputableInPolyTime (run B) encTrial encReport := by
  have h := loop_time B
  have ht := h.fst'.prod (finish_time.comp ((id' (encIn := encTrial)).prod h.snd'))
  unfold run
  simpa only [Function.comp_def,id_eq] using ht

theorem trial (B : DenseLP.Machine) :
    ExecSites.Good (run B) ∧ RunsInPolyTime encTrial encReport (run B) :=
  ⟨good B,runs_iff.mpr (run_time B)⟩

end ThinTrees.Runtime.Attempt
