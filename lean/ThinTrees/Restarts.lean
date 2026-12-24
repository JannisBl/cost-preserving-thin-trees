module

public import ThinTrees.MarkedTests
public import ThinTrees.FormOracle

@[expose] public section
/-! # Restarting the matrix loop after a failed test

Each failure identifies a Taylor query at a valid prefix, with a batch
of separated classes for that query. Only the selected site is replaced.
The sum of the ranks and the original packing are unchanged.
-/
noncomputable section
namespace ThinTrees.Refined
open Form

variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  {C K : ℝ}

def rounds (P : Pool T) :=
  ⌈16 * (Fintype.card (Fin n × Option P.Edge) : ℝ) / (margin n / budget T)^2⌉₊

def Finished (A : Refined T) : Prop :=
  let P := A.pool
  Completed (record P) (gamma t) (allowance t) (margin n) (budget T)
    P.group ground T.load (rounds P)

def Failed (C : ℝ) (A : Refined T) : Prop :=
  let P := A.pool
  let ρ := margin n / budget T
  ∃ a, Taylor.Sufficient (ρ/4 * rounds P) ρ a ∧
    (∀ k, Taylor.Sufficient (ρ/4 * rounds P) ρ k → a ≤ k) ∧
    Interrupted (record P) (gamma t) (allowance t) (margin n) (budget T)
      P.group ground T.load (Rejected P C) (rounds P) a

/-- The rejected class identifies a radius cut or a program on the
chosen cyclic matching of the quotient being replaced. -/
def RejectedAt (C : ℝ) (A : Refined T) (i : Fin A.q)
    (U W : Finset (Fin ((A.site i).rank+1))) (Q : Blocks A.pool) : Prop := by
  classical
  exact Triangle (totalTest Q) (eps T) ∧ ∃ (F : Batch A.pool Q C) (j : Fin F.count),
    ¬ (F.items j).Passed ∧ A.Trigger (F.items j).geom.selection i U W

def FailedAt (C : ℝ) (A : Refined T) (i : Fin A.q)
    (U W : Finset (Fin ((A.site i).rank+1))) : Prop :=
  let P := A.pool
  let ρ := margin n / budget T
  ∃ a, Taylor.Sufficient (ρ/4 * rounds P) ρ a ∧
    (∀ k, Taylor.Sufficient (ρ/4 * rounds P) ρ k → a ≤ k) ∧
    Interrupted (record P) (gamma t) (allowance t) (margin n) (budget T)
      P.group ground T.load (RejectedAt C A i U W) (rounds P) a

/-- Replay the failed class on the very same Taylor prefix. No test on
an unrelated matching or an arbitrary partition of sites is required. -/
theorem Failed.split_at {A : Refined T} (bad : Failed C A)
    (tests : Site.Demand.AllTests t) (ht : 200 * (tau t : ℝ) ≤ t)
    (hk : 4 * (kappa t : ℝ) * Real.sqrt t ≤ tau t) :
    ∃ i : Fin A.q, ∃ U W, (A.site i).Test t (tau t) U W ∧ FailedAt C A i U W := by
  classical
  obtain ⟨a,hs,hmin,j,hj,L,p,hp,hQ,htri,F,hF⟩ := bad
  unfold Classes.Passed at hF
  obtain ⟨r,hr⟩ := not_forall.mp hF
  let D := F.items r
  rcases A.check_marks tests D.marks D.load D.k D.geom ht hk with
    ⟨i,U,W,cause,test⟩ | ⟨_,hpair,hball⟩
  · exact ⟨i,U,W,test,a,hs,hmin,j,hj,L,p,hp,hQ,htri,F,r,hr,cause⟩
  exact (hr ⟨hpair,hball⟩).elim

theorem Failed.split {A : Refined T} (bad : Failed C A)
    (tests : Site.Demand.AllTests t) (ht : 200 * (tau t : ℝ) ≤ t)
    (_hp : 0 < kappa t) (hk : 4 * (kappa t : ℝ) * Real.sqrt t ≤ tau t) :
    ∃ i : Fin A.q, ∃ U W, (A.site i).Test t (tau t) U W := by
  obtain ⟨i,U,W,test,_⟩ := bad.split_at tests ht hk
  exact ⟨i,U,W,test⟩

def replace (A : Refined T) (can : Site.CanSplit G t) (i : Fin A.q)
    {U W} (test : (A.site i).Test t (tau t) U W) : Refined T :=
  A.expand (A.amend i (Site.descend can _ (A.ready i) test).choose)

theorem replace_count (A : Refined T) (can : Site.CanSplit G t) (i : Fin A.q)
    {U W} (test : (A.site i).Test t (tau t) U W) :
    (A.replace can i test).q = A.q + 1 :=
  A.expand_count i _ (Site.descend can _ (A.ready i) test).choose_spec

/-- The failed prefix is discarded. Its packing T remains the parameter of
the new family. The count records only the restarts, not the last success. -/
inductive Run (C : ℝ) : Refined T → Refined T → ℕ → Prop
  | finish (A : Refined T) (h : A.Finished) : Run C A A 0
  | restart {A B : Refined T} {k : ℕ}
      (can : Site.CanSplit G t) (i : Fin A.q) {U W}
      (test : (A.site i).Test t (tau t) U W) (bad : FailedAt C A i U W)
      (tail : Run C (A.replace can i test) B k) : Run C A B (k+1)

theorem Run.finished {A B : Refined T} {k : ℕ} (run : Run C A B k) : B.Finished := by
  induction run with
  | finish _ h => exact h
  | restart _ _ _ _ _ ih => exact ih

theorem Run.result {A B : Refined T} {k : ℕ} (run : Run C A B k) :
    B.pool.Averaged ∧ B.q = A.q + k ∧ k ≤ n - A.q := by
  induction run with
  | finish A h => exact ⟨Completed.average h,by simp,by omega⟩
  | @restart D E r can i U W test _ tail ih =>
    have := E.size
    rw [replace_count] at ih
    exact ⟨ih.1,by omega,by omega⟩

/-- Each call starts a fresh Taylor run for the current family. The proof
applies the size bound to every new family, including the last one. -/
theorem run (A : Refined T) (hn : 0 < n)
    (can : Site.CanSplit G t) (tests : Site.Demand.AllTests t)
    (hp : 0 < kappa t) (hk : 4 * (kappa t : ℝ) * Real.sqrt t ≤ tau t)
    (hs : Small t C K) (hK : 0 ≤ K) (hm : MarkedEstimate K) (hc : Centers C) :
    ∃ B k, Run C A B k := by
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have trial := Form.trial A.pool hn hs hK hm hc
  have out : A.Finished ∨ Failed C A :=
    attempt (record_psd A.pool) (Nat.cast_nonneg _)
      (by unfold margin; positivity) (budget_pos T) trial
  rcases out with h|bad
  · exact ⟨A,0,.finish A h⟩
  obtain ⟨i,U,W,test,cause⟩ := bad.split_at tests can.large hk
  obtain ⟨B,k,tail⟩ := run (A.replace can i test) hn can tests hp hk hs hK hm hc
  exact ⟨B,k+1,.restart can i test cause tail⟩
termination_by n - A.q
decreasing_by
  have h := (A.replace can i test).size
  rw [replace_count] at h ⊢
  omega

end ThinTrees.Refined
