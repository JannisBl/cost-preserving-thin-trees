module

public import ThinTrees.RuntimeRAMTrace
public import ThinTrees.RuntimeRAMStep
public import ThinTrees.RuntimeBounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds

@[expose] public section

/-! # Multitape polynomial time for a complete LP RAM execution

A polynomial step count alone would allow iterated squaring to produce
exponentially long register values. We use both parts of the optimization
theorem, the step count and the precision bound, to bound every tape prefix.
All input parameters and the initial tape must be generated in polynomial
time from the same binary input.
-/

namespace ThinTrees.DenseLP.Machine.BitRAM
open OAI.Optimization.LinearProgramming.RAM
open Turing.MultiTapeTM

variable (P : Machine)

def capacity (s : ℕ) :=
  2 * P.code.length + 5 + 2 * (cells P s * (2 * (3 * P.precision s + 3) + 1)) +
    cells P s * (2 * P.addresses s + 1)

theorem capacity_poly : Time.Poly (capacity P) := by
  unfold capacity
  repeat' first | exact cells_poly P | exact P.precision_poly | exact P.addresses_poly |
    exact Time.Poly.const _ | apply Time.Poly.add | apply Time.Poly.mul

theorem clip_length {s : ℕ} {u : State ℚ} (hp : u.pc ≤ P.code.length)
    (hq : scalarBound (P.precision s) u) (hn : ∀ j, u.index j ≤ P.addresses s) :
    (enc (clip (cells P s) u)).length ≤ capacity P s := by
  have hq' : (encList encRat ((List.range (cells P s)).map u.data)).length ≤
      cells P s * (2 * (3 * P.precision s + 3) + 1) := by
    refine length_encList_le_mul encRat (by simp) ?_
    intro q h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    have hw := (width_le_ratBits _).trans (hq i)
    unfold width at hw
    rw [length_encRat]
    omega
  have hn' : (encList encUnary ((List.range (cells P s)).map u.index)).length ≤
      cells P s * (2 * P.addresses s + 1) := by
    refine length_encList_unary_le (by simp) ?_
    intro j h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact hn i
  simp only [clip,enc,length_encProd,encBool_apply,List.length_singleton,encUnary_apply,
    List.length_replicate,capacity]
  omega

theorem run_time {α : Type} {encIn : α ↪ List Bool} {s m d : α → ℕ} {xs : α → List ℚ}
    (hs : ComputableInPolyTime s encIn encUnary)
    (hm : ComputableInPolyTime m encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hx : ComputableInPolyTime xs encIn (encList encRat))
    (h : ∀ x, ∃ (A : Matrix (Fin (m x)) (Fin (d x)) ℚ) (b : Fin (m x) → ℚ) (c : Fin (d x) → ℚ),
      xs x = tape A b c ∧ 0 < m x ∧ 0 < d x ∧ m x ≤ s x + 1 ∧ d x ≤ s x + 1 ∧
      totalBits (xs x) ≤ input (s x)) :
    ComputableInPolyTime (fun x => run P (s x) (m x) (d x) (xs x)) encIn enc := by
  have hi := initial_time ((cells_poly P).unary.comp hs) hm hd hx
  have hb := ((capacity_poly P).unary.comp hs).polyBounded_length
  refine ComputableInPolyTime.iterate (P.instructions_poly.unary.comp hs) hi
    (tick_time P.code) hb ?_
  intro x i _
  obtain ⟨A,b,c,he,hm₀,hd₀,hm',hd',ht⟩ := h x
  rw [he] at ht
  obtain ⟨u,hu,hp,hq,hn⟩ := (trajectory P hm₀ hd₀ hm' hd' ht).1 i
  simp only [Function.comp_apply,he,hu,encUnary_apply,List.length_replicate]
  exact clip_length P hp hq hn

end ThinTrees.DenseLP.Machine.BitRAM
