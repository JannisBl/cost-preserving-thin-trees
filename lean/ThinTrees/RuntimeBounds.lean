module

public import ThinTrees.TimePoly
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds

@[expose] public section

/-! Connect the size polynomials used in the manuscript proofs to CSLib's
machine model. We use unary counters only for quantities that are themselves
polynomially bounded. Rational data use the binary encoding throughout. -/

namespace ThinTrees
open Turing.MultiTapeTM

namespace Time.Poly

theorem bounded {f : ℕ → ℕ} (hf : Poly f) : Cslib.PolynomiallyBounded f := by
  induction hf with
  | id => exact .id
  | const c => exact .const c
  | add _ _ ha hb => exact ha.add hb
  | mul _ _ ha hb => exact ha.mul hb

theorem unary {f : ℕ → ℕ} (hf : Poly f) : ComputableInPolyTime f encUnary encUnary := by
  induction hf with
  | id => exact .id'
  | const c => exact .const c
  | add _ _ ha hb => exact .unary_add' ha hb
  | mul _ _ ha hb => exact .unary_mul' ha hb

end Time.Poly

namespace Runtime
variable {α β : Type} {input : α ↪ List Bool} {output : β ↪ List Bool} {f : α → β}

/-- A single deterministic multitape machine for all input sizes.
The same polynomial bounds both time and visited work cells. -/
def RunsInPolyTime (input : α ↪ List Bool) (output : β ↪ List Bool) (f : α → β) : Prop :=
  ∃ c d : ℕ, ComputableInTimeAndSpace f input output
    (fun x => c * ((input x).length + 2)^d) (fun x => c * ((input x).length + 2)^d)

theorem runs_iff : RunsInPolyTime input output f ↔ ComputableInPolyTime f input output := by
  constructor
  · rintro ⟨c,d,h⟩
    have hp : Cslib.PolynomiallyBounded (fun n => c * (n+2)^d) := by fun_prop
    exact ⟨_,_,hp,hp,h⟩
  intro h
  obtain ⟨c,d,hc⟩ := computableInPolyTime_exists_timeAndSpace h
  exact ⟨c,d,hc.mono (fun x => by gcongr; omega) (fun x => by gcongr; omega)⟩

end Runtime
end ThinTrees
