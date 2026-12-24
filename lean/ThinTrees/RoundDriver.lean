module

public import ThinTrees.RoundHistory

@[expose] public section

/-! # The guarded matrix loop for one decomposition

There are three exits. The loop can stop with an unsuccessful attempt,
report the actual site test which caused a restart, or return a complete
rational history. The clock and the comparison never see the threshold
from the asymptotic analysis.
-/

noncomputable section
namespace ThinTrees.Refined
open Form

variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}

structure Fault (A : Refined T) where
  index : Fin A.q
  left : Finset (Fin ((A.site index).rank+1))
  right : Finset (Fin ((A.site index).rank+1))
  cause : (A.site index).Test t (tau t) left right

abbrev Reply (A : Refined T) := Fault A ⊕ {r : Row A.pool // r.ValidAt}
abbrev Respond (A : Refined T) := Panel A.pool → Option (Reply A)
abbrev Result (A : Refined T) := Option (Fault A ⊕ History A.pool)

variable {A : Refined T} (f : Respond A)

/-- A semantic specification of the per-query rule. It requires only
one local answer at a time. The full history is private to the loop. -/
def Available (f : Respond A) :=
  ∀ Q, Test (asBlocks Q) → match f Q with
    | none => False
    | some (.inl _) => True
    | some (.inr r) => accept Q r.val = true

def next (j : ℕ) (H : History A.pool) : Result A :=
  let Q := panel A.pool H j
  match f Q with
  | none => none
  | some (.inl w) => some (.inl w)
  | some (.inr r) =>
    if accept Q r.val then some (.inr (Function.update H j r.val)) else none

def play : ℕ → Result A
  | 0 => some (.inr (fun _ => ⟨0,0⟩))
  | j+1 => match play j with
    | some (.inr H) => next f j H
    | stop => stop

def attemptLoop := play f (ticks n t (Fintype.card A.pool.Edge))

theorem play_invariant (hn : 0 < n) {j : ℕ} (hj : j ≤ rounds A.pool) :
    match play f j with
    | none => ¬ Available f
    | some (.inl _) => True
    | some (.inr H) => ValidHistory H j := by
  induction j with
  | zero => exact fun i h => by omega
  | succ j ih =>
    have prev := ih (by omega)
    rw [play]
    cases he : play f j with
    | none => rw [he] at prev; exact prev
    | some a =>
      cases a with
      | inl w => trivial
      | inr H =>
        have hv : ValidHistory H j := by rw [he] at prev; exact prev
        have ht := panel_test hn (Nat.le_of_succ_le hj) hv
        dsimp only [next]
        cases ha : f (panel A.pool H j) with
        | none =>
          intro ready
          have hh := ready _ ht
          rw [ha] at hh
          exact hh
        | some a =>
          cases a with
          | inl w => trivial
          | inr r =>
            dsimp only
            by_cases h : accept (panel A.pool H j) r.val = true
            · rw [ite_eq_left h]
              exact hv.extend hn hj r.property h
            rw [ite_eq_right h]
            intro ready
            have hh := ready _ ht
            rw [ha] at hh
            exact h hh

theorem active (hn : 0 < n) (hf : Available f) :
    (∃ w, attemptLoop f = some (.inl w)) ∨
      ∃ H, attemptLoop f = some (.inr H) ∧ ValidHistory H (rounds A.pool) := by
  rw [attemptLoop,time_eq]
  have h := play_invariant f hn (le_refl (rounds A.pool))
  cases he : play f (rounds A.pool) with
  | none => rw [he] at h; exact False.elim (h hf)
  | some r =>
    cases r with
    | inl w => exact .inl ⟨w,rfl⟩
    | inr H => rw [he] at h; exact .inr ⟨H,rfl,h⟩

theorem finish_valid (hn : 0 < n) {H : History A.pool} (he : attemptLoop f = some (.inr H)) :
    ValidHistory H (rounds A.pool) := by
  rw [attemptLoop,time_eq] at he
  have h := play_invariant f hn (le_refl (rounds A.pool))
  rw [he] at h
  exact h

end ThinTrees.Refined
