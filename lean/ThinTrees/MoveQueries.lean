module

public import Mathlib

@[expose] public section

/-! # Counting oracle queries in the legal-move search

A query tree describes computations that may choose later queries as a
function of all earlier answers. Its cost is counted on the executed path.
-/

namespace ThinTrees.MoveSearch

inductive Plan (Q A X : Type) where
  | done (x : X)
  | ask (q : Q) (next : A → Plan Q A X)

namespace Plan

variable {Q A X Y S T : Type}

def run (oracle : Q → A) : Plan Q A X → X
  | done x => x
  | ask q k => (k (oracle q)).run oracle

def cost (oracle : Q → A) : Plan Q A X → ℕ
  | done _ => 0
  | ask q k => (k (oracle q)).cost oracle + 1

def bind (p : Plan Q A X) (f : X → Plan Q A Y) : Plan Q A Y :=
  match p with
  | done x => f x
  | ask q k => ask q (fun a => (k a).bind f)

def translate (sub : Q → Plan S T A) : Plan Q A X → Plan S T X
  | done x => done x
  | ask q k => (sub q).bind (fun a => (k a).translate sub)

@[simp] theorem run_bind (p : Plan Q A X) (f : X → Plan Q A Y) (oracle : Q → A) :
    (p.bind f).run oracle = (f (p.run oracle)).run oracle := by
  induction p with
  | done x => rfl
  | ask q k ih => simp only [bind, run, ih]

@[simp] theorem cost_bind (p : Plan Q A X) (f : X → Plan Q A Y) (oracle : Q → A) :
    (p.bind f).cost oracle = p.cost oracle + (f (p.run oracle)).cost oracle := by
  induction p with
  | done x => simp [bind, run, cost]
  | ask q k ih =>
    simp only [bind, run, cost, ih]
    omega

@[simp] theorem run_translate (sub : Q → Plan S T A) (p : Plan Q A X) (oracle : S → T) :
    (p.translate sub).run oracle = p.run (fun q => (sub q).run oracle) := by
  induction p with
  | done x => rfl
  | ask q k ih => simp only [translate, run_bind, ih, run]

theorem cost_translate (sub : Q → Plan S T A) (p : Plan Q A X) (oracle : S → T)
    (m : ℕ) (h : ∀ q, (sub q).cost oracle ≤ m) :
    (p.translate sub).cost oracle ≤ p.cost (fun q => (sub q).run oracle) * m := by
  induction p with
  | done x => simp [translate, cost]
  | ask q k ih =>
    simp only [translate, cost_bind, cost, Nat.succ_mul]
    rw [add_comm]
    exact Nat.add_le_add (ih _) (h _)

end Plan

variable {m : ℕ}

abbrev Subsets (m : ℕ) := Finset (Fin m)
abbrev IndependencePlan (m : ℕ) (X : Type) := Plan (Subsets m) Bool X
abbrev MinPlan (m : ℕ) := Plan (Subsets m) ℤ (Subsets m)

def Submodular (f : Subsets m → ℤ) : Prop :=
  ∀ X Y, f (X ∪ Y) + f (X ∩ Y) ≤ f X + f Y

/-- Query interface for the integer submodular minimizer (IFF, Theorem 3.7).
The parameter q bounds its number of calls on the relevant value range. -/
structure Minimizes (minimize : MinPlan m) (q C : ℕ) : Prop where
  correct (f : Subsets m → ℤ) : Submodular f → (∀ S, |f S| ≤ C) →
    ∀ S, f (minimize.run f) ≤ f S
  calls (f : Subsets m → ℤ) : Submodular f → (∀ S, |f S| ≤ C) →
    minimize.cost f ≤ q

end ThinTrees.MoveSearch
