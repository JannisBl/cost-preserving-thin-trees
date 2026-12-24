-- Adapted for this Lean toolchain and module system. See Vendor/README.md.
module

public import OAI.Optimization.LinearProgramming.Geometry.PostGram
public import OAI.Optimization.LinearProgramming.Geometry.PostPivotLayout
public import OAI.Optimization.LinearProgramming.Geometry.UniformGramCore

@[expose] public section

/-! The fixed Gram, residual, and Frank–Wolfe instruction block shared by the
rational scalar-size proof and the ordered-field caller. -/
namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Geometry

open RAM

def afterPrefixBlock : Block :=
  .seq PostPivotLayout.prepare (.seq uniformGramBlock postGramLabel)

def afterPrefixTime (r n : ℕ) : ℕ := 64*(r+n+1)^2 + uniformGramTime r n + postGramTime r n

end Geometry
end LinearProgramming
end Optimization
end OAI
