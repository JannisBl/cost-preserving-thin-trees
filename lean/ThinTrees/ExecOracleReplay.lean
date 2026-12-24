module

public import ThinTrees.ExecOracleModel

@[expose] public section

/-! # Deterministic query-by-query execution

A controller maps an original input and a transcript to a request and a
tentative result. The result becomes final exactly when there is no request.
The only operation entrusted to the independence oracle is evaluating one
fixed-width word. Every other operation, including adding the reply to the
transcript, has a uniform deterministic multitape implementation.
-/

namespace ThinTrees.ExecOracle
open Turing.MultiTapeTM ComputableInPolyTime
open ThinTrees.Runtime

variable {A B : Type} {ea : A ↪ Word} {eb : B ↪ Word} {f : Test → A → B} {width : A → ℕ}

def check (n : ℕ) (o : Test) (w : Word) := if w.length = n then o w else false

@[simp] theorem check_mask {m : ℕ} (o : Test) (S : Marginal.Label m) :
    check m o (maskOf S) = o (maskOf S) := by simp [check]

abbrev Controller (A B : Type) := History × A → Option Word × B
abbrev encAnswer := encProd encHistory (encProd encBits encBool)
abbrev encRequest (eb : B ↪ Word) := encProd (encSilentOption encBits) eb

def record (p : History × Word × Bool) : History :=
  (if p.2.2 then p.2.1 :: p.1.1 else p.1.1,p.2.1 :: p.1.2)

def advance (c : Controller A B) (o : Test) (x : A) (t : History) : History :=
  (c (t,x)).1.elim t (fun w => record (t,w,o w))

def state (c : Controller A B) (o : Test) (x : A) (j : ℕ) : History :=
  (advance c o x)^[j] ([],[])

def result (c : Controller A B) (o : Test) (x : A) (j : ℕ) := c (state c o x j,x)

/-- The controller, the reply update, and a polynomial clock and tape bound.
Every request has exactly the declared width. No information about the
cost of a computation implementing the oracle itself is assumed. -/
def Machine (f : Test → A → B) (ea : A ↪ Word) (eb : B ↪ Word) (width : A → ℕ) : Prop :=
  ∃ (c : Controller A B) (p : ℕ → ℕ), Time.Poly p ∧
    RunsInPolyTime (encProd encHistory ea) (encRequest eb) c ∧
    RunsInPolyTime encAnswer encHistory record ∧
    ∀ o x, ∃ k ≤ p (ea x).length,
      (∀ j ≤ k, (encHistory (state c o x j)).length ≤ p (ea x).length) ∧
      (∀ j < k, ∃ w, (result c o x j).1 = some w ∧ w.length = width x) ∧
      result c o x k = (none,f o x)

theorem record_time : RunsInPolyTime encAnswer encHistory record := by
  have ht := fst encHistory (encProd encBits encBool)
  have ha := snd encHistory (encProd encBits encBool)
  have hw := replicate (const 1) ha.fst'
  exact runs_iff.mpr ((ha.snd'.ite (listAppend' hw ht.fst') ht.fst').prod
    (listAppend' hw ht.snd'))

/-- Skip out-of-range lookups in the simulation by marking such requests
as already answered negatively. This leaves the simulated answers unchanged. -/
def extend (n : ℕ) (t : History) (l : Log) : History :=
  (t.1,t.2 ++ l.filter (fun w => decide (w.length ≠ n)))

def controller (f : Test → A → B) (width : A → ℕ) (q : Test → A → Log) : Controller A B :=
  fun r =>
    let l := q (read r.1) r.2
    (miss (extend (width r.2) r.1 l) l,f (read r.1) r.2)

theorem controller_time {q : Test → A → Log}
    (hw : ComputableInPolyTime width ea encUnary)
    (ht : ComputableInPolyTime (fun p : History × A =>
      (f (read p.1) p.2,q (read p.1) p.2)) (encProd encHistory ea) (encProd eb encLog)) :
    RunsInPolyTime (encProd encHistory ea) (encRequest eb) (controller f width q) := by
  have hx := fst (encProd encHistory ea) encBits
  have hv := snd (encProd encHistory ea) encBits
  have he := filterWithInput (test := fun r w => decide (w.length ≠ width r.2))
    ht.snd' ((length_bits.comp hv).decide_ne (hw.comp hx.snd'))
  have hl := listAppend' (fst encHistory ea).snd' he
  exact runs_iff.mpr ((findWithInput (test := fun (r : History × A) w =>
    decide (w ∉ (extend (width r.2) r.1 (q (read r.1) r.2)).2)) ht.snd'
    (ComputableInPolyTime.decide_not (decide_mem (hl.comp hx) hv))).prod ht.fst')

/-- The transcript stores distinct keys on the real computation path.
In particular, its size does not depend on simulated off-path queries. -/
structure Invariant (n : ℕ) (o : Test) (l : Log) (t : History) : Prop where
  correct : Correct t o
  yes : t.1 ⊆ t.2
  width : ∀ w ∈ t.2, w.length = n
  fresh : t.2.Nodup
  count : t.1.length ≤ t.2.length
  path : t.2 ⊆ l

namespace Invariant
variable {n : ℕ} {o : Test} {t : History} {l : Log}

theorem empty (n : ℕ) (o : Test) (l : Log) : Invariant n o l ([],[]) := by
  constructor <;> simp [Correct]

theorem extended (h : Invariant n o l t) (r : Log) :
    Correct (extend n t r) (check n o) := by
  intro w hw
  rcases List.mem_append.mp hw with hm | hm
  · simp only [check,h.width w hm,↓reduceIte]; exact h.correct w hm
  · have hn : w.length ≠ n := of_decide_eq_true (List.mem_filter.mp hm).2
    have hh : w ∉ t.1 := fun hy => hn (h.width w (h.yes hy))
    simp [check,hn,read,extend,hh]

theorem add (h : Invariant n o l t) {w : Word} (hw : w ∉ t.2)
    (hn : w.length = n) (hl : w ∈ l) : Invariant n o l (record (t,w,o w)) := by
  have hy : w ∉ t.1 := fun h' => hw (h.yes h')
  constructor
  · intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · cases o u <;> simp [record,read,hy]
    · have hne : u ≠ w := by rintro rfl; contradiction
      have hc := h.correct u hu
      cases ho : o w <;> simpa [read,record,ho,hne] using hc
  · intro u hu
    cases ho : o w <;> simp only [record,ho,Bool.false_eq_true,↓reduceIte,List.mem_cons] at hu ⊢
    · exact .inr (h.yes hu)
    · exact Or.imp_right (fun h' => h.yes h') hu
  · intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hn
    exact h.width _ hu
  · exact List.nodup_cons.mpr ⟨hw,h.fresh⟩
  · have hc := h.count
    cases o w <;> simp [record] <;> omega
  · intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hl
    exact h.path hu

theorem length_le (h : Invariant n o l t) : t.2.length ≤ l.length := by
  rw [← List.toFinset_card_of_nodup h.fresh]
  have hs : t.2.toFinset ⊆ l.toFinset := fun _ hm => List.mem_toFinset.mpr (h.path (List.mem_toFinset.mp hm))
  exact (Finset.card_le_card hs).trans (List.toFinset_card_le l)

theorem encoded (h : Invariant n o l t) :
    (encHistory t).length ≤ 2 * (l.length * (2*n+1)) + 1 + l.length * (2*n+1) := by
  rw [encHistory,length_encProd]
  have ht := length_encList_le_mul encBits h.length_le (b := n) (fun w hw => (h.width w hw).le)
  have hy := length_encList_le_mul encBits (h.count.trans h.length_le) (b := n)
    (fun w hw => (h.width w (h.yes hw)).le)
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ hy) _) ht

end Invariant
end ThinTrees.ExecOracle
