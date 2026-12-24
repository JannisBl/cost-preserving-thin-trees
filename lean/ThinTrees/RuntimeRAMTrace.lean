module

public import ThinTrees.RuntimeRAMDefs

@[expose] public section

/-! # Agreement with the LP RAM trace, including all indirect accesses -/

namespace ThinTrees.DenseLP.Machine.BitRAM
open OAI.Optimization.LinearProgramming.RAM

theorem read_map {α : Type} [Zero α] {n j : ℕ} (f : ℕ → α) (hj : j < n) :
    read ((List.range n).map f) j = f j := by
  simp [read,List.getElem?_range hj]

private theorem write_map {α : Type} [Zero α] (n : ℕ) (f : ℕ → α) (j : ℕ) (x : α) :
    write ((List.range n).map f) j x = (List.range n).map (Function.update f j x) := by
  simp only [write,List.length_map,List.length_range]
  apply List.map_congr_left
  intro i hi
  rw [read_map f (List.mem_range.mp hi),Function.update_apply]

private theorem exec_eq {n : ℕ} {i : Instr} {u v : State ℚ} (he : execInstr i u = some v)
    (hd : direct i < n) (hi : ∀ j, u.index j < n) :
    exec i (clip n u) = clip n v := by
  cases i <;> simp only [execInstr] at he <;> simp only [direct] at hd <;> try split at he
  all_goals cases he
  all_goals
    simp (disch := first | apply hi | omega) only
      [exec,clip,State.putData,State.putIndex,putQ,putN,read_map,write_map,Rat.cast_id]
  all_goals first | rfl | simp_all only [ite_eq_left, ite_false]

variable (P : Machine)

private theorem tick_eq {s : ℕ} {u v : State ℚ} (he : step P.code u = some v)
    (hi : ∀ j, u.index j ≤ P.addresses s) :
    tick P.code (clip (cells P s) u) = clip (cells P s) v := by
  unfold step at he
  split at he
  · next i ho hp =>
      have hd := List.le_sum_of_mem (List.mem_map.mpr
        ⟨i,List.mem_of_getElem? hp,(rfl : direct i = direct i)⟩)
      have h : direct i < cells P s := by unfold cells; omega
      have h' : ∀ j, u.index j < cells P s := by
        intro j
        have := hi j
        unfold cells
        omega
      have he' := exec_eq he h h'
      simpa only [tick,dispatch,clip,ho,Option.isSome_none,Bool.false_eq_true,ite_false,hp,
        Option.map_some,Option.getD_some] using he'
  cases he

private theorem trace_eq {m d s k : ℕ} {xs : List ℚ} {t : Fin (k+1) → State ℚ}
    (ht : Trace P.code (start [m,d] xs) k t)
    (hm : m ≤ s+1) (hd : d ≤ s+1) (hk : k ≤ P.instructions s) (i : Fin (k+1)) :
    (tick P.code)^[i.val] (initial (cells P s) m d xs) = clip (cells P s) (t i) := by
  induction i using Fin.induction with
  | zero => rw [ht.1]; rfl
  | succ i ih =>
    rw [Fin.val_succ,Function.iterate_succ_apply',show i.val = i.castSucc.val from rfl,ih]
    exact tick_eq P (ht.2 i) (P.trace_index ht hm hd hk _)

private theorem tick_halt {u : State ℚ} (h : u.output ≠ none) (n : ℕ) :
    tick P.code (clip n u) = clip n u := by
  simp [tick,clip,Option.isSome_iff_ne_none,h]

private theorem pc_at_halt {u v : State ℚ} {i : Instr} (he : execInstr i u = some v)
    (ho : u.output = none) (hh : v.output ≠ none) : v.pc = u.pc := by
  cases i <;> simp only [execInstr] at he <;> try split at he
  all_goals cases he
  all_goals first | rfl | (exfalso; exact hh ho)

private theorem pc_step {u v : State ℚ} (he : step P.code u = some v) :
    u.pc ≤ P.code.length ∧ (v.output ≠ none → v.pc ≤ P.code.length) := by
  unfold step at he
  split at he
  · next i ho hp =>
      have h := (List.getElem?_eq_some_iff.mp hp).choose
      exact ⟨h.le,fun hh => (pc_at_halt he ho hh).le.trans h.le⟩
  cases he

private theorem pc_trace {m d k : ℕ} {xs : List ℚ} {t : Fin (k+1) → State ℚ}
    (ht : Trace P.code (start [m,d] xs) k t)
    (hh : (t (Fin.last k)).output ≠ none) (i : Fin (k+1)) :
    (t i).pc ≤ P.code.length := by
  refine Fin.lastCases ?_ (fun j => (pc_step P (ht.2 j)).1) i
  have aux (j : Fin (k+1)) (h : (t j).output ≠ none) : (t j).pc ≤ P.code.length := by
    cases j using Fin.cases with
    | zero => rw [ht.1]; exact Nat.zero_le _
    | succ j => exact (pc_step P (ht.2 j)).2 h
  exact aux _ hh

variable {s m d : ℕ} {A : Matrix (Fin m) (Fin d) ℚ} {b : Fin m → ℚ} {c : Fin d → ℚ}

theorem trajectory (hm : 0 < m) (hd : 0 < d) (hm' : m ≤ s+1) (hd' : d ≤ s+1)
    (hb : totalBits (tape A b c) ≤ input s) :
    (∀ i : ℕ, ∃ u : State ℚ,
      (tick P.code)^[i] (initial (cells P s) m d (tape A b c)) = clip (cells P s) u ∧
      u.pc ≤ P.code.length ∧ scalarBound (P.precision s) u ∧ ∀ j, u.index j ≤ P.addresses s) ∧
    run P s m d (tape A b c) = clip (cells P s) (P.execute A b c) := by
  obtain ⟨k,t,ht,hk,hw,ho,he⟩ := P.execution A b c hm hd
  have hk' : k ≤ P.instructions s := by
    apply hk.trans
    unfold instructions polyBound
    gcongr
  have hh : (t (Fin.last k)).output ≠ none := by
    rcases ho with (⟨h,_⟩|⟨h,_⟩|⟨h,_⟩) <;> simp [h]
  have hlast (i : ℕ) (hi : k ≤ i) :
      (tick P.code)^[i] (initial (cells P s) m d (tape A b c)) = clip (cells P s) (t (Fin.last k)) := by
    rw [← Nat.sub_add_cancel hi,Function.iterate_add_apply]
    have hl := trace_eq P ht hm' hd' hk' (Fin.last k)
    rw [Fin.val_last] at hl
    rw [hl, Function.iterate_fixed (tick_halt P hh _)]
  refine ⟨fun i => ?_,by rw [he]; exact hlast _ hk'⟩
  obtain ⟨j,hj⟩ : ∃ j : Fin (k+1),
      (tick P.code)^[i] (initial (cells P s) m d (tape A b c)) = clip (cells P s) (t j) := by
    by_cases h : k ≤ i
    · exact ⟨_, hlast i h⟩
    · exact ⟨⟨i,by omega⟩, trace_eq P ht hm' hd' hk' ⟨i,by omega⟩⟩
  refine ⟨t j,hj,pc_trace P ht hh j,fun r => (hw j r).trans ?_,P.trace_index ht hm' hd' hk' j⟩
  unfold precision polyBound
  gcongr

theorem run_data (hm : 0 < m) (hd : 0 < d) (hm' : m ≤ s+1) (hd' : d ≤ s+1)
    (hb : totalBits (tape A b c) ≤ input s) {j : ℕ} (hj : j < cells P s) :
    ((run P s m d (tape A b c)).2.2.1)[j]?.getD 0 = (P.execute A b c).data j := by
  rw [(trajectory P hm hd hm' hd' hb).2]
  exact read_map _ hj

end ThinTrees.DenseLP.Machine.BitRAM
