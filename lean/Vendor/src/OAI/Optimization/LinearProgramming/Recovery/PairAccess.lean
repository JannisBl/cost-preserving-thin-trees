-- Adapted for this Lean toolchain and module system. See Vendor/README.md.
module

public import OAI.Optimization.LinearProgramming.Recovery.PairBuilderProgram
public import OAI.Optimization.LinearProgramming.RAM.CallableScopedAccess

@[expose] public section

/-! The pair builder's isolated normal calls and actual leaf blocks have fixed access operands. -/
namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Recovery
namespace PairBuilder
open RAM RAM.Callable

instance program_fixedAccess (rev : Bool) : Fragment.FixedAccess (program rev) := by
  unfold program firstCall firstExport residualCall residualExport lastCall lastExport «meta» header normalCall receive copyRows Fragment.stage Odd.leaf
  infer_instance

end PairBuilder
end Recovery
end LinearProgramming
end Optimization
end OAI
