module

public import ThinTrees.RuntimeEntropyOrder
public import ThinTrees.ThresholdRatValue

@[expose] public section

/-! # Explicit coordinate orders for the midpoint program

An active edge is followed by the same edge in the opposite side block.
Grid and bin indices come from the generated tables. -/

namespace ThinTrees.ExecTemplate
open Midpoint.Program RuntimeEntropy.ChartOrder

variable {E G D : Type} [Fintype E] [Fintype G] [Fintype D]

def vertex (e : Index E) : Index (E × Bool) :=
  ((Equiv.prodComm E Bool).trans (prod flag e)).trans
    (finCongr (Fintype.card_congr (Equiv.prodComm Bool E)))

def block (e : Index E) := prod (vertex e) (vertex e)

def chart (e : Index E) (g : Index G) (d : Index D) : Index (Chart.K E G D) :=
  let v := sum (block e) e
  sum (block e) (sum e (sum (prod g (sum flag v)) (prod d v)))

theorem vertex_left (e : Index E) (i : E) :
    (vertex e (i,false)).val = (e i).val := by
  change (e i).val + Fintype.card E * 0 = _
  simp

theorem vertex_right (e : Index E) (i : E) :
    (vertex e (i,true)).val = Fintype.card E + (e i).val := by
  change (e i).val + Fintype.card E * 1 = _
  simp [add_comm]

open Matrix Midpoint Threshold

variable [DecidableEq E]

def witness (e : Index E) (x : Chart.K E G D → ℚ) (j : D) :=
  (Optimization.Symmetric.eliminate (List.ofFn (vertex e).symm) (Entropy.kernel x j)).getD 0

noncomputable def eval (e : Index E) (R : Program (E × Bool) E G D)
    (σ : E → ℝ) (U : Finset E) (β : ℚ) (x : Chart.K E G D → ℚ)
    (r : Row E G D) (y : Chart.K E G D → ℚ) :=
  match r with
  | .psd j => witness e x j ⬝ᵥ (Entropy.kernel y j) *ᵥ witness e x j
  | _ => ratValue R σ U β x r y

end ThinTrees.ExecTemplate
