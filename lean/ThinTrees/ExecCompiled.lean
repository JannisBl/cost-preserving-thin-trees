module

public import ThinTrees.ExecScores
public import ThinTrees.ExecTemplate

@[expose] public section

/-! # The numerical compilation theorem for all odd-set programs -/

namespace ThinTrees.Runtime.ExecPrize
open Marginal PrizeAlgorithm

theorem compiles (M : DenseLP.Machine) : Compiles M ExecTemplate.build := by
  intro m b O l p ε hi
  have he : 0 < ε := by exact_mod_cast hi.2.2.2.2.1
  let x := (maskOf O,List.ofFn p,ε,⌈ε⁻¹⌉₊)
  exact ExecTemplate.build_spec_general M O p ε b hi.2.2.1 (pos hi) hi.2.2.2.2.1
    (ExecGrid.grid x) (ExecGrid.nodup x) (ExecGrid.grid_entries O p ε _ he (Nat.le_ceil _))

theorem explicit_half (M : DenseLP.Machine) (ls : LightSpanner) :
    ∃ Λ₀, 1 ≤ Λ₀ ∧ ∀ m, ∃ A : Half m Λ₀,
      A.queries = (libraryOracles m).queries ∧ A.run = plan M ExecTemplate.build :=
  half M _ (compiles M) ls.input

end ThinTrees.Runtime.ExecPrize
