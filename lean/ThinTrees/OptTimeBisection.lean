module

public import ThinTrees.PrizePrepared

@[expose] public section

/-! # Ellipsoid calls on the executed path of Lemma 3.6

We implement the guarded bisection loop as an adaptive query tree and
prove that it evaluates to the manuscript's estimator. The call count and
binary bounds hold for every answer sequence.
-/

namespace ThinTrees.MoveSearch.Plan

variable {Q A X Y : Type}

/-- Queries along a single execution, allowing adaptive choices. -/
def logQueries (oracle : Q → A) : Plan Q A X → List Q
  | .done _ => []
  | .ask q next => q :: (next (oracle q)).logQueries oracle

@[simp] theorem log_bind (p : Plan Q A X) (f : X → Plan Q A Y) (oracle : Q → A) :
    (p.bind f).logQueries oracle =
      p.logQueries oracle ++ (f (p.run oracle)).logQueries oracle := by
  induction p with
  | done x => rfl
  | ask q k ih => simp only [bind, logQueries, run, ih, List.cons_append]

@[simp] theorem log_length (p : Plan Q A X) (oracle : Q → A) :
    (p.logQueries oracle).length = p.cost oracle := by
  induction p with
  | done x => rfl
  | ask q k ih => simp only [cost, logQueries, ih, List.length_cons]

theorem log_translate {S T : Type} (sub : Q → Plan S T A) (p : Plan Q A X) (oracle : S → T)
    (P : S → Prop) (h : ∀ q, ∀ s ∈ (sub q).logQueries oracle, P s) :
    ∀ s ∈ (p.translate sub).logQueries oracle, P s := by
  induction p with
  | done _ => simp [translate,logQueries]
  | ask q f ih =>
    rw [translate, log_bind]
    intro s hs
    exact (List.mem_append.mp hs).elim (h q s) (ih _ s)

end ThinTrees.MoveSearch.Plan

namespace ThinTrees.Optimization
open MoveSearch

variable {b : ℕ} {M ν r : ℚ}

def gsTest (run : ℚ → ℚ → ℚ → Bool) (M ν r : ℚ) (β : ℚ) :=
  run β (ν/(32*M)) (ν/(16*M)*r)

/-- All ellipsoid parameters are sent together. -/
abbrev GSQuery := ℚ × ℚ × ℚ

def gsOracle (run : ℚ → ℚ → ℚ → Bool) (q : GSQuery) := run q.1 q.2.1 q.2.2

def gsPass (M ν r : ℚ) : ℕ → Plan GSQuery Bool (ℚ × ℚ)
  | 0 => .done (-M,M)
  | n+1 => (gsPass M ν r n).bind fun I =>
    if I.2-I.1 ≤ ν then .done I else
    let β := (I.1 + I.2)/2
    .ask (β,ν/(32*M),ν/(16*M)*r) fun answer => .done
      (if answer then (β-ν/16,I.2) else (I.1,β+ν/8))

def gsOptimize (M r ν : ℚ) : Plan GSQuery Bool ℚ :=
  (gsPass M ν r (rounds M ν)).bind fun I => .done ((I.1+I.2)/2)

theorem gsPass_run (run : ℚ → ℚ → ℚ → Bool) (n : ℕ) :
    (gsPass M ν r n).run (gsOracle run) = (step (gsTest run M ν r) ν)^[n] (-M,M) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [gsPass,Plan.run_bind,ih,Function.iterate_succ_apply',step]
    split <;> rfl

theorem gsOptimize_run (run : ℚ → ℚ → ℚ → Bool) :
    (gsOptimize M r ν).run (gsOracle run) = Midpoint.Program.optimize run M r ν := by
  rw [gsOptimize,Plan.run_bind,gsPass_run]
  rfl

theorem gsPass_cost (run : GSQuery → Bool) (n : ℕ) :
    (gsPass M ν r n).cost run ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [gsPass,Plan.cost_bind]
    split <;> simp only [Plan.cost] <;> omega

open PrizeAlgorithm

def SmallQuery (b : ℕ) (q : GSQuery) : Prop :=
  Bits (thresholdWidth b) q.1 ∧ Bits (thresholdWidth b) q.2.1 ∧ Bits (thresholdWidth b) q.2.2

theorem gsPass_bits (hs : SearchBounds M r ν b) (run : ℚ → ℚ → ℚ → Bool)
    (n : ℕ) (hn : n ≤ rounds M ν) :
    ∀ q ∈ (gsPass M ν r n).logQueries (gsOracle run), SmallQuery b q := by
  induction n with
  | zero => simp [gsPass,Plan.logQueries]
  | succ n ih =>
    rw [gsPass,Plan.log_bind]
    intro q hq
    rcases List.mem_append.mp hq with hq|hq
    · exact ih (by omega) _ hq
    split at hq
    · simp [Plan.logQueries] at hq
    simp only [Plan.logQueries,List.mem_singleton] at hq
    subst q
    rw [gsPass_run]
    exact ⟨hs.threshold _ n (by omega),hs.entropy,hs.inner⟩

theorem gsOptimize_bounds (hs : SearchBounds M r ν b) (run : ℚ → ℚ → ℚ → Bool) :
    let Q := gsOptimize M r ν
    Q.cost (gsOracle run) ≤ searches b ∧
    (∀ q ∈ Q.logQueries (gsOracle run), SmallQuery b q) ∧
    Bits (thresholdWidth b) (Midpoint.Program.optimize run M r ν) := by
  simp only [gsOptimize,Plan.cost_bind,Plan.cost,add_zero,Plan.log_bind,
    Plan.logQueries,List.append_nil]
  exact ⟨(gsPass_cost _ _).trans hs.rounds,gsPass_bits hs run _ le_rfl,
    hs.threshold (gsTest run M ν r) _ le_rfl⟩

end ThinTrees.Optimization

namespace ThinTrees.MoveSearch.Plan

variable {Q A X S : Type}

def tagQuery (f : Q → S) : Plan Q A X → Plan S A X
  | .done x => .done x
  | .ask q k => .ask (f q) fun v => tagQuery f (k v)

@[simp] theorem run_tagQuery (f : Q → S) (p : Plan Q A X) (o : S → A) :
    (p.tagQuery f).run o = p.run (o ∘ f) := by
  induction p with
  | done x => rfl
  | ask q k ih => simp [tagQuery,run,ih]

@[simp] theorem log_tagQuery (f : Q → S) (p : Plan Q A X) (o : S → A) :
    (p.tagQuery f).logQueries o = (p.logQueries (o ∘ f)).map f := by
  induction p with
  | done x => rfl
  | ask q k ih => simp [tagQuery,logQueries,ih]

@[simp] theorem cost_tagQuery (f : Q → S) (p : Plan Q A X) (o : S → A) :
    (p.tagQuery f).cost o = p.cost (o ∘ f) := by
  rw [← log_length,log_tagQuery,List.length_map,log_length]

end ThinTrees.MoveSearch.Plan
