-- Adapted for this Lean toolchain and module system. See Vendor/README.md.
module

public import Mathlib.Data.Nat.Notation

@[expose] public section

/-! The operation budget for publishing a tagged rational of the given encoded length. -/
namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Compression

def taggedReplyClock (k : ℕ) := 2*k*(16*k+17)+2*k*(16*k+18)+76*k+205

end Compression
end LinearProgramming
end Optimization
end OAI
