-- Adapted for this Lean toolchain and module system. See Vendor/README.md.
module

public import OAI.Optimization.LinearProgramming.NormalSubspace.Main
public import OAI.Optimization.LinearProgramming.PriceGame.ExtremalSign
public import OAI.Optimization.LinearProgramming.Compression.ServiceTheorem

@[expose] public section

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace NormalSubspace

theorem normal_decision : Nonempty Spec :=
  normal_decision_of_primitives PriceGame.extremalSignRecovery Compression.onlineMinorCompression

end NormalSubspace
end LinearProgramming
end Optimization
end OAI
