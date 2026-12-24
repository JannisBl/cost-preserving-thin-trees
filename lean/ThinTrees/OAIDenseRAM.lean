module

public import ThinTrees.OAIDenseLayout
public import OAI.Optimization.LinearProgramming.Specification

@[expose] public section


/-! # Uniform RAM execution for the external rational LP theorem

Keep the actual program and all of its traces. The solver reads its result
from the deterministic interpreter after the instruction bound, freezing
a halted state. The instruction count depends only on the dimensions.
The width bound uses the binary length of every entry on the scalar tape.
-/

namespace ThinTrees.DenseLP
open OAI.Optimization.LinearProgramming (lpInput OptimizationOutput StronglyPolynomialOptimization)
open OAI.Optimization.LinearProgramming.RAM

variable {m d : ℕ}

def tape (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) (c : Fin d → ℚ) :=
  lpInput A b ++ List.ofFn c

theorem width_le_ratBits (x : ℚ) : width x ≤ ratBits x := by
  have hn := Nat.size_le.mpr (Nat.lt_log2_self (n := x.num.natAbs))
  have hd := Nat.size_le.mpr (Nat.lt_log2_self (n := x.den))
  unfold width ratBits
  omega

lemma log_le_size (n : ℕ) : n.log2 ≤ n.size := by
  by_cases h : n = 0
  · subst n; decide
  rw [Nat.log2_eq_log_two]
  exact (Nat.log_lt_of_lt_pow h (Nat.lt_size_self n)).le

theorem ratBits_le {x : ℚ} {s : ℕ} (h : width x ≤ s) : ratBits x ≤ 3+s+s := by
  have := log_le_size x.num.natAbs
  have := log_le_size x.den
  unfold width at h
  unfold ratBits
  omega

theorem tape_length (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) (c : Fin d → ℚ) :
    (tape A b c).length = m*d+m+d := by
  simp [tape,lpInput,List.length_flatten,List.map_ofFn,List.sum_ofFn,Nat.add_assoc]

theorem tape_bits {A : Matrix (Fin m) (Fin d) ℚ} {b : Fin m → ℚ} {c : Fin d → ℚ} {s : ℕ}
    (ha : ∀ i j, width (A i j) ≤ s) (hb : ∀ i, width (b i) ≤ s) (hc : ∀ j, width (c j) ≤ s) :
    totalBits (tape A b c) ≤ (m*d+m+d)*(3+s+s) := by
  have aux (l : List ℚ) (h : ∀ x ∈ l, width x ≤ s) : totalBits l ≤ l.length*(3+s+s) := by
    induction l with
    | nil => simp [totalBits]
    | cons x l ih =>
      rw [List.length_cons,Nat.succ_mul,add_comm _ (3+s+s)]
      exact Nat.add_le_add (ratBits_le (h x List.mem_cons_self))
        (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))
  rw [← tape_length A b c]
  apply aux
  intro x hx
  simp only [tape,lpInput,List.mem_append,List.mem_flatten,List.mem_ofFn] at hx
  rcases hx with ((⟨l,⟨i,rfl⟩,hj⟩|⟨i,rfl⟩)|⟨j,rfl⟩)
  · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hj
    exact ha _ _
  · exact hb _
  exact hc _

/-- The program and all four constants are uniform in both dimensions. -/
structure Machine where
  code : Program
  count : ℕ
  exponent : ℕ
  coeff : ℕ
  degree : ℕ
  runs : ∀ (m d : ℕ), 0 < m → 0 < d →
    ∀ (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) (c : Fin d → ℚ),
    ∃ (k : ℕ) (t : Fin (k+1) → State ℚ),
      Trace code (start [m,d] (tape A b c)) k t ∧ k ≤ polyBound count exponent (m+d) ∧
      (∀ i, scalarBound (polyBound coeff degree (totalBits (tape A b c))) (t i)) ∧
      OptimizationOutput A b c (t (Fin.last k))

theorem machine_of_optimization (h : StronglyPolynomialOptimization) : Nonempty Machine := by
  obtain ⟨p,c,e,u,v,hr⟩ := h
  exact ⟨⟨p,c,e,u,v,hr⟩⟩

namespace Machine
variable (P : Machine) (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) (c : Fin d → ℚ)

def advance (s : State ℚ) : State ℚ := (step P.code s).getD s

def execute :=
  P.advance^[polyBound P.count P.exponent (m+d)] (start [m,d] (tape A b c))

lemma state_at {s : State ℚ} {k : ℕ} {t : Fin (k+1) → State ℚ} (h : Trace P.code s k t)
    (i : Fin (k+1)) : P.advance^[i.val] s = t i := by
  rcases i with ⟨l,hl⟩
  change P.advance^[l] s = _
  induction l with
  | zero => exact h.1.symm
  | succ l ih =>
    rw [Function.iterate_succ_apply',ih (by omega)]
    exact congrArg (fun a => Option.getD a (t ⟨l,by omega⟩)) (h.2 ⟨l,by omega⟩)

lemma trace_last {s : State ℚ} {k l : ℕ} {t : Fin (k+1) → State ℚ}
    (h : Trace P.code s k t) (hkl : k ≤ l) (hh : (t (Fin.last k)).output ≠ none) :
    P.advance^[l] s = t (Fin.last k) := by
  have he : P.advance (t (Fin.last k)) = t (Fin.last k) := by
    unfold advance step
    cases ho : (t (Fin.last k)).output with
    | none => exact (hh ho).elim
    | some u => rfl
  rw [← Nat.sub_add_cancel hkl,Function.iterate_add_apply]
  have ht : P.advance^[k] s = t (Fin.last k) := P.state_at h (Fin.last k)
  rw [ht,Function.iterate_fixed he]

theorem execution (hm : 0 < m) (hd : 0 < d) :
    ∃ (k : ℕ) (t : Fin (k+1) → State ℚ),
      Trace P.code (start [m,d] (tape A b c)) k t ∧
      k ≤ polyBound P.count P.exponent (m+d) ∧
      (∀ i, scalarBound (polyBound P.coeff P.degree (totalBits (tape A b c))) (t i)) ∧
      OptimizationOutput A b c (t (Fin.last k)) ∧ P.execute A b c = t (Fin.last k) := by
  obtain ⟨k,t,ht,hk,hw,ho⟩ := P.runs m d hm hd A b c
  refine ⟨k,t,ht,hk,hw,ho,P.trace_last ht hk ?_⟩
  rcases ho with (⟨h,_⟩|⟨h,_⟩|⟨h,_⟩) <;> simp [h]

theorem output (hm : 0 < m) (hd : 0 < d) : OptimizationOutput A b c (P.execute A b c) := by
  obtain ⟨_,_,_,_,_,ho,he⟩ := P.execution A b c hm hd
  exact he.symm ▸ ho

def instructions (s : ℕ) := polyBound P.count P.exponent (s+1+(s+1))
def input (s : ℕ) := ((s+1)*(s+1)+(s+1)+(s+1))*(3+(s+1)+(s+1))
def precision (s : ℕ) := polyBound P.coeff P.degree (input s)

theorem instructions_poly : Time.Poly P.instructions := by
  change Time.Poly (fun s => P.instructions s)
  unfold instructions polyBound
  repeat' first | exact Time.Poly.id | exact Time.Poly.const _ | apply Time.Poly.pow |
    apply Time.Poly.mul | apply Time.Poly.add

theorem input_poly : Time.Poly input := by
  unfold input
  repeat' first | exact Time.Poly.id | exact Time.Poly.const _ | apply Time.Poly.mul | apply Time.Poly.add

theorem precision_poly : Time.Poly P.precision :=
  .mul (.const _) ((input_poly.add (.const 1)).pow _)

end Machine
end ThinTrees.DenseLP
