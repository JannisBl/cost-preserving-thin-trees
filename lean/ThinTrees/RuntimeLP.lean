module

public import ThinTrees.RuntimeLPResult
public import ThinTrees.RuntimeRAM

@[expose] public section

/-! # A single binary machine for exact rational optimization -/

namespace ThinTrees.DenseLP.Binary
open Turing.MultiTapeTM ComputableInPolyTime Machine

theorem registers_time (P : Machine) :
    ComputableInPolyTime (registers P) encInstance BitRAM.enc := by
  refine BitRAM.run_time P size_time rows_time cols_time scalars_time ?_
  intro z
  obtain ⟨A,b,c,he⟩ := exists_data z
  exact ⟨A,b,c,he,Nat.succ_pos _,Nat.succ_pos _,by unfold size; omega,
    by unfold size; omega,input_bound z⟩

theorem solve_time (P : Machine) :
    ComputableInPolyTime (solve P) encInstance encAnswer := by
  have hl := (registers_time P).snd'.snd'.fst'
  have hz := snd (encList encVec) encAnswer
  exact (block_time hl (const 0) (length_list' hz.snd')).prod
    (block_time hl cols_time (length_list' hz.fst'))

/-- The same polynomial-time algorithm serves every pair of finite index types.
For a feasible bounded instance the answer contains optimal primal and dual
vectors with equal objective values by `Machine.valid`. -/
theorem optimization (P : Machine) :
    Runtime.RunsInPolyTime encInstance encAnswer (solve P) ∧
    ∀ {I J : Type} [Fintype I] [Fintype J] (A : Matrix I J ℚ) (b : I → ℚ) (c : J → ℚ),
      solve P (request A b c) = answer (P.solver.run A b c) :=
  ⟨Runtime.runs_iff.mpr (solve_time P), solve_request P⟩

end ThinTrees.DenseLP.Binary
