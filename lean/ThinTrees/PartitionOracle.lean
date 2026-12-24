module

public import ThinTrees.SiteForestTransfer

@[expose] public section

/-! # Graphic matroid partition via an independence oracle

All queries concern subsets of the available edge set. Agreement of
the oracle with graphic independence on that domain suffices to recover
the greedy forests and every evaluation of the rank objective.
-/

namespace ThinTrees.PackingAlgorithm.Partial.Sim
open MoveSearch Finset

variable {m n b q : ℕ} {oracle : Subsets m → Bool} {X : Type}

def batch (p : Fin b → IndependencePlan m X) (d : X) :
    List (Fin b) → IndependencePlan m (Fin b → X)
  | [] => .done (fun _ => d)
  | i :: l => (p i).bind fun x => (batch p d l).bind fun y => .done (Function.update y i x)

def collect (p : Fin b → IndependencePlan m X) (defaultValue : X) :
    IndependencePlan m (Fin b → X) := batch p defaultValue (List.finRange b)

theorem collect_spec (p : Fin b → IndependencePlan m X) (defaultValue : X)
    (hc : ∀ i, (p i).cost oracle ≤ q) :
    (collect p defaultValue).run oracle = (fun i => (p i).run oracle) ∧
      (collect p defaultValue).cost oracle ≤ b*q := by
  have aux (l : List (Fin b)) :
      (∀ i ∈ l, (batch p defaultValue l).run oracle i = (p i).run oracle) ∧
      (batch p defaultValue l).cost oracle ≤ l.length*q := by
    induction l with
    | nil => simp [batch,Plan.cost]
    | cons i l ih =>
      simp only [batch,Plan.cost_bind,Plan.run_bind,Plan.run,Plan.cost,add_zero,
        List.length_cons,Nat.succ_mul]
      refine ⟨fun j hj => ?_,?_⟩
      · by_cases h : j = i
        · simp [h]
        rw [Function.update_of_ne h]
        exact ih.1 _ ((List.mem_cons.mp hj).resolve_left h)
      rw [add_comm]
      exact Nat.add_le_add ih.2 (hc i)
  obtain ⟨hr,hc⟩ := aux (List.finRange b)
  exact ⟨funext fun i => hr i (by simp),by simpa [collect] using hc⟩

variable {P : Subsets m} {G : Graph (n+1) m} {U : Family m b}

private lemma greedy_eq (h : ∀ I ⊆ P, oracle I = CostLP.acyclic G I)
    (l : List (Fin m)) (I : Subsets m) (hl : l.toFinset ⊆ P) (hi : I ⊆ P) :
    (greedy l I).run oracle = (greedy l I).run (CostLP.acyclic G) := by
  induction l generalizing I with
  | nil => rfl
  | cons e l ih =>
    rw [List.toFinset_cons,insert_subset_iff] at hl
    have hs := insert_subset hl.1 hi
    simp only [greedy,Plan.run,h _ hs]
    exact ih _ hl.2 (by split <;> assumption)

def extractAll (U : Family m b) : IndependencePlan m (Family m b) :=
  collect (fun i => greedy (order (U i)) ∅) ∅

theorem extract_spec (h : ∀ I ⊆ P, oracle I = CostLP.acyclic G I)
    (hu : ∀ i, U i ⊆ P) :
    (extractAll U).run oracle = (fun i => PackingAlgorithm.extract G (U i)) ∧
      (extractAll U).cost oracle ≤ b*m := by
  have hc (i : Fin b) : (greedy (order (U i)) ∅).cost oracle ≤ m := by
    simpa [greedy_calls,order] using card_le_univ (U i)
  obtain ⟨hr,hc⟩ := collect_spec (fun i => greedy (order (U i)) ∅) ∅ hc
  refine ⟨hr.trans (funext fun i => ?_),hc⟩
  exact greedy_eq h _ ∅ (by simpa [order] using hu i) (empty_subset _)

def evaluate (P : Subsets m) (U : Family m b) (c : Fin m → ℕ) (S : Subsets m) :
    IndependencePlan m ℤ :=
  (extractAll (fun i => U i ∪ (S ∩ P))).bind fun A =>
    .done ((∑ i, (A i).card) + UnionRank.outside c (S ∩ P) : ℕ)

theorem evaluate_spec (h : ∀ I ⊆ P, oracle I = CostLP.acyclic G I)
    (hu : ∀ i, U i ⊆ P) (c : Fin m → ℕ) (S : Subsets m) :
    (evaluate P U c S).run oracle = PackingAlgorithm.objective G U c (S ∩ P) ∧
      (evaluate P U c S).cost oracle ≤ b*m := by
  have hU (i : Fin b) : U i ∪ (S ∩ P) ⊆ P := union_subset (hu i) inter_subset_right
  obtain ⟨hr,hc⟩ := extract_spec h hU
  simp only [evaluate,Plan.run_bind,Plan.run,Plan.cost_bind,Plan.cost,add_zero,hr]
  exact ⟨rfl,hc⟩

end ThinTrees.PackingAlgorithm.Partial.Sim
