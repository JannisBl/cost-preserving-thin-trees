-- Adapted for this Lean toolchain and module system. See Vendor/README.md.
module

public import Mathlib

@[expose] public section

namespace OAI

section

namespace KS.W12.RowDot

abbrev put (s : Fin 29 → List Bool) (j : Fin 29) (v : List Bool) := Function.update s j v

end KS.W12.RowDot

end

end OAI
