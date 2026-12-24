module

public import ThinTrees.OAIDenseRAM

@[expose] public section

/-! # Address registers during LP optimization

In a fixed RAM program an address comes from an input dimension,
a literal, or a register, possibly incremented by one per instruction.
This gives a bound even on the numerical value of each indirect address.
-/

namespace ThinTrees.DenseLP.Machine
open OAI.Optimization.LinearProgramming.RAM

def literal : Instr → ℕ
  | .addrConst _ x => x
  | _ => 0

private lemma exec_index {s t : State ℚ} {i : Instr} {n : ℕ}
    (he : execInstr i s = some t) (hl : literal i ≤ n) (hs : ∀ j, s.index j ≤ n) :
    ∀ j, t.index j ≤ n+1 := by
  have next (j : ℕ) := (hs j).trans (Nat.le_succ n)
  have write {d x : ℕ} (hx : x ≤ n+1) (j : ℕ) : (s.putIndex d x).index j ≤ n+1 := by
    by_cases h : j = d
    · simpa [h,State.putIndex] using hx
    simpa [h,State.putIndex] using next j
  cases i <;> simp only [execInstr] at he <;> try split at he
  all_goals cases he
  all_goals first | exact next | apply write
  · exact hl.trans (Nat.le_succ n)
  · exact next _
  · exact Nat.succ_le_succ (hs _)
  · exact (Nat.sub_le _ _).trans (next _)
  · exact next _
  exact next _

variable (P : Machine)

def literals := (P.code.map literal).sum

private lemma step_index {s t : State ℚ} {n : ℕ}
    (he : step P.code s = some t) (hl : P.literals ≤ n) (hs : ∀ j, s.index j ≤ n) :
    ∀ j, t.index j ≤ n+1 := by
  unfold step at he
  split at he
  · next i _ hi =>
      exact exec_index he ((List.le_sum_of_mem
        (List.mem_map.mpr ⟨i,List.mem_of_getElem? hi,rfl⟩)).trans hl) hs
  cases he

def addresses (s : ℕ) := P.literals + (s+1) + P.instructions s

theorem addresses_poly : Time.Poly P.addresses :=
  .add (.add (.const _) (.add .id (.const 1))) P.instructions_poly

lemma trace_index {s m d k : ℕ} {xs : List ℚ} {t : Fin (k+1) → State ℚ}
    (ht : Trace P.code (start [m,d] xs) k t) (hm : m ≤ s+1) (hd : d ≤ s+1)
    (hk : k ≤ P.instructions s) (i : Fin (k+1)) (j : ℕ) :
    (t i).index j ≤ P.addresses s := by
  have aux (i : Fin (k+1)) : ∀ j, (t i).index j ≤ P.literals + (s+1) + i.val := by
    induction i using Fin.induction with
    | zero =>
      rw [ht.1]
      rintro (_|_|j) <;> simp [start] <;> omega
    | succ i ih =>
      exact P.step_index (n := P.literals + (s+1) + i.val) (ht.2 i) (by omega) ih
  apply (aux i j).trans
  unfold addresses
  gcongr
  exact (Nat.lt_succ_iff.mp i.isLt).trans hk

end ThinTrees.DenseLP.Machine
