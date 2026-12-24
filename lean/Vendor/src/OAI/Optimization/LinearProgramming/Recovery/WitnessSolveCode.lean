-- Adapted for this Lean toolchain and module system. See Vendor/README.md.
module

public import OAI.Optimization.LinearProgramming.Recovery.WitnessSolveSize
public import OAI.Optimization.LinearProgramming.Elimination.UniformSolve
public import OAI.Optimization.LinearProgramming.Recovery.WitnessExportCore
public import OAI.Optimization.LinearProgramming.RAM.CallableReentrant
public import OAI.Optimization.LinearProgramming.RAM.CallableOddCalls
public import OAI.Optimization.LinearProgramming.RAM.CallableScopedAccess

@[expose] public section

/-! The fixed rectangular solver fragment and its physical caller-window export. -/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Recovery
namespace WitnessSolve

open RAM RAM.Callable

def call : Fragment :=
  Fragment.stage (.invoke Elimination.uniformSolveProgram 1 (Odd.sink (.index 1)))

def program : Fragment := .seq call WitnessExport.program

def time (d m cap : ℕ) : ℕ := callTime d m cap + WitnessExport.time d

instance program_fixedAccess : Fragment.FixedAccess program := by
  unfold program call Fragment.stage
  infer_instance

end WitnessSolve
end Recovery
end LinearProgramming
end Optimization
end OAI
