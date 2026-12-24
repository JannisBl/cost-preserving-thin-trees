module

public import ThinTrees.ExecAttemptStep
public import ThinTrees.ExecAttemptMean

@[expose] public section

/-! # History invariant and exact readout of the trial

A successful response extends the history by one accepted row.
A split records a failed local density test. A guarded exit can
occur only outside the range where all estimates are favorable. -/

namespace ThinTrees.Runtime.Attempt
open Turing.MultiTapeTM ComputableInPolyTime Refined Marginal
open ExecSites (Trial encTrial Report encReport Sound)
open Deletion.Visit (Out stopped)
open Centers (query splitCode)

variable {n m t : ℕ} {G : Graph (n+1) m} {z : QVector m} {T : Pack G (real z) t}
  (B : DenseLP.Machine) (A : Refined T) (v : Refined.Prices A)

def Exit (c : Out) := (c = stopped ∧ ¬ Favorable t) ∨ ∃ w : Fault A, c = splitCode w

theorem exit_ne {c : Out} (hc : Exit A c) : c ≠ [] := by
  rcases hc with ⟨rfl,_⟩ | ⟨w,rfl⟩ <;> simp [splitCode,stopped,Deletion.Visit.found]

theorem reply (L : LeafLP.Order A.pool.Edge) (R : Panel A.pool)
    (hn : 0 < n) (ht : 0 < t) (hQ : Form.Test (asBlocks R)) :
    let y := respond B (Centers.query L R)
    (y.1 = [] ∧ ∃ r : Row A.pool, r.ValidAt ∧ accept R r = true ∧ y.2 = entry L r) ∨
      Exit A y.1 := by
  intro y
  rcases TriangleScan.correct L R B hn ht hQ with ⟨hs,X,hx,hX⟩|h
  · have hr := Centers.row_eq L R X
    have hc : Centers.row (Centers.query L R).1.1 (TriangleScan.answer B (Centers.query L R)).2 =
        (L.elems.map (prizes R),Series.pack L (rowQ R X).blocks,accept R (rowQ R X)) := by
      rw [hx]
      exact hr
    obtain ⟨hv,hp⟩ := row_spec R hn ht hX
    by_cases ha : accept R (rowQ R X) = true
    · left
      simp only [y,respond,hs,hc,ha,List.length_nil,↓reduceIte]
      exact ⟨trivial,_,hv,ha,rfl⟩
    right
    simp only [y,respond,hs,hc,ha,List.length_nil,↓reduceIte]
    exact Or.inl ⟨rfl,fun hf => ha (hp hf.scale)⟩
  have he := exit_ne A h
  have hh := mt List.length_eq_zero_iff.mp he
  right
  simp only [y,respond,ite_eq_right hh]
  exact h

def Valid (j : ℕ) (s : State) :=
  (s.1 = [] ∧ ∃ H : History A.pool, ValidHistory H j ∧ s.2 = rows (ExecSites.order A.pool) H j) ∨
    Exit A s.1

lemma rows_extend {P : Pool T} (L : LeafLP.Order P.Edge) (H : History P) (j : ℕ) (r : Row P) :
    rows L (Function.update H j r) (j+1) = rows L H j ++ [entry L r] := by
  rw [rows_succ,Function.update_self]
  congr 1
  apply List.map_congr_left
  intro k hk
  rw [Function.update_of_ne (List.mem_range.mp hk).ne]

variable (hn : 0 < n) (ht : 0 < t) (hz : real z ∈ G.poly)
include hn ht hz

theorem step_valid {s : State} {j : ℕ} (hj : j < Refined.rounds A.pool) (hs : Valid A j s) :
    Valid A (j+1) (step B (input A v) s) := by
  rcases hs with ⟨he,H,hH,hr⟩|hf
  · rw [step,ite_eq_left (by simp [he]),hr,view_eq A v hz hn hj.le hH,attach_eq A v hz]
    rcases reply B A (ExecSites.order A.pool) _ hn ht (panel_test hn hj.le hH)
      with ⟨hc,r,hv,hp,hq⟩|hx
    · refine Or.inl ⟨hc,_,hH.extend hn hj hv hp,?_⟩
      rw [rows_extend]
      exact congrArg (fun a => rows (ExecSites.order A.pool) H j ++ [a]) hq
    exact Or.inr hx
  rw [step,ite_eq_right (mt List.length_eq_zero_iff.mp (exit_ne A hf))]
  exact Or.inr hf

theorem loop_valid :
    Valid A (Refined.rounds A.pool) (loop B (input A v)) := by
  rw [loop,rounds_eq A v hz]
  generalize he : Refined.rounds A.pool = k
  have hk : k ≤ Refined.rounds A.pool := he.ge
  clear he
  induction k with
  | zero => exact Or.inl ⟨rfl,fun _ => ⟨0,0⟩,fun i hi => by omega,rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact step_valid B A v hn ht hz hk (ih (by omega))

def run (B : DenseLP.Machine) (x : Trial) : Report :=
  let s := loop B x
  (s.1, finish x s.2)

theorem valid : Sound A (run B (input A v)) := by
  rcases loop_valid B A v hn ht hz with ⟨hs,H,hH,h⟩|hf
  · refine Or.inl ⟨hs,H,hH,?_⟩
    simp only [run,h,finish_eq A v hz]
  rcases hf with hf | ⟨w,h⟩
  · exact Or.inr (Or.inl hf)
  exact Or.inr (Or.inr ⟨w.index,w.left,w.right,h,w.cause⟩)

omit hn ht hz in
theorem good : ExecSites.Good (run B) := by
  intro n m t G z T A v hn ht hz
  exact valid B A v hn ht.pos hz

end ThinTrees.Runtime.Attempt
