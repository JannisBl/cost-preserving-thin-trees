module

public import ThinTrees.OAIDenseProofs
public import ThinTrees.OAIDenseAddresses

@[expose] public section

/-! # Exact dense LP on the verified rational RAM

Each invocation of `solver` reads the output of the same finite program.
The `ledger` theorem identifies the trace, tape and instruction and precision
bounds for that invocation, including LPs with no rows or no columns.
-/

noncomputable section
namespace ThinTrees.DenseLP
open Layout
open OAI.Optimization.LinearProgramming (readVector OptimizationOutput StronglyPolynomialOptimization)
open OAI.Optimization.LinearProgramming.RAM

namespace Machine

variable (P : Machine) {I J : Type} [Fintype I] [Fintype J]
    (A : Matrix I J ℚ) (b : I → ℚ) (c : J → ℚ)

def finalState := P.execute (Layout.coeff A) (pack b) (pack c)

def solution : (J → ℚ) × (I → ℚ) :=
  let u := P.finalState A b c
  (read (readVector u 0 (Fintype.card J + 1)),
    read (readVector u (Fintype.card J + 1) (Fintype.card I + 1)))

theorem valid (hf : ∃ x, Feasible A b x) (hb : ∃ M, ∀ x, Feasible A b x → obj c x ≤ M) :
    let z := P.solution A b c
    Feasible A b (cast z.1) ∧ (∀ i, 0 ≤ z.2 i) ∧ (∀ j, ∑ i, z.2 i * A i j = c j) ∧
      obj c (cast z.1) = obj b (cast z.2) := by
  have hf' : ∃ x, Feasible (Layout.coeff A) (pack b) x := by
    obtain ⟨x,hx⟩ := hf
    exact ⟨pack x,(Layout.feasible A b _).mpr (by rw [read_pack]; exact hx)⟩
  have hb' : ∃ M, ∀ x, Feasible (Layout.coeff A) (pack b) x → obj (pack c) x ≤ M := by
    obtain ⟨M,hM⟩ := hb
    refine ⟨M,fun x hx => ?_⟩
    rw [Layout.value]
    exact hM _ ((Layout.feasible A b _).mp hx)
  have ho := P.output (Layout.coeff A) (pack b) (pack c) (Nat.succ_pos _) (Nat.succ_pos _)
  obtain ⟨_,hp,hn,hd,he⟩ := read_optimum ho hf' hb'
  refine ⟨(Layout.feasible A b _).mp hp,fun i => hn (slot i),Layout.dual A c _ hd,?_⟩
  rw [Layout.value,Layout.value] at he
  exact he

theorem ledger (s : ℕ) (hi : Fintype.card I ≤ s) (hj : Fintype.card J ≤ s)
    (ha : ∀ i j, width (A i j) ≤ s) (hb : ∀ i, width (b i) ≤ s)
    (hc : ∀ j, width (c j) ≤ s) :
    let m := Fintype.card I + 1
    let d := Fintype.card J + 1
    let xs := tape (Layout.coeff A) (pack b) (pack c)
    totalBits xs ≤ input s ∧ ∃ (k : ℕ) (t : Fin (k+1) → State ℚ),
      Trace P.code (start [m,d] xs) k t ∧ k ≤ P.instructions s ∧
      (∀ i, scalarBound (P.precision s) (t i)) ∧
      OptimizationOutput (Layout.coeff A) (pack b) (pack c) (t (Fin.last k)) ∧
      P.finalState A b c = t (Fin.last k) := by
  obtain ⟨k,t,ht,hk,hw,ho,he⟩ :=
    P.execution (Layout.coeff A) (pack b) (pack c) (Nat.succ_pos _) (Nat.succ_pos _)
  obtain ⟨ha',hb',hc'⟩ := Layout.widths A b c s ha hb hc
  have hs : totalBits (tape (Layout.coeff A) (pack b) (pack c)) ≤ input s :=
    (tape_bits ha' hb' hc').trans (by unfold input; gcongr)
  refine ⟨hs,k,t,ht,hk.trans ?_,fun i j => (hw i j).trans ?_,ho,he⟩
  · unfold instructions polyBound
    gcongr
  unfold precision polyBound
  gcongr

theorem dimensions (s : ℕ) (hi : Fintype.card I ≤ s) (hj : Fintype.card J ≤ s)
    (ha : ∀ i j, width (A i j) ≤ s) (hb : ∀ i, width (b i) ≤ s)
    (hc : ∀ j, width (c j) ≤ s) :
    let z := P.solution A b c
    (∀ j, width (z.1 j) ≤ P.precision s) ∧ (∀ i, width (z.2 i) ≤ P.precision s) := by
  obtain ⟨_,k,t,_,_,hw,_,he⟩ := P.ledger A b c s hi hj ha hb hc
  have h (j : ℕ) : width ((P.finalState A b c).data j) ≤ P.precision s := by
    rw [he]
    exact (width_le_ratBits _).trans (hw _ _)
  exact ⟨fun j => h (0 + (slot j).val),fun i => h (Fintype.card J + 1 + (slot i).val)⟩

def solver : Solver P.precision where
  poly := P.precision_poly
  run := P.solution
  spec := P.valid
  width := P.dimensions

end Machine

theorem solver_of_optimization (h : StronglyPolynomialOptimization) :
    ∃ f, Nonempty (Solver f) := by
  obtain ⟨P⟩ := machine_of_optimization h
  exact ⟨P.precision,⟨P.solver⟩⟩

end ThinTrees.DenseLP
