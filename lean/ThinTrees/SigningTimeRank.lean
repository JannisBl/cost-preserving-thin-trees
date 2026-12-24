module

public import ThinTrees.TreePacking
public import ThinTrees.CostForest
public import ThinTrees.MoveRank

@[expose] public section

/-! # Testing each common packing size with a submodular minimizer

This is the rank criterion in the proof of tree packing. A transfer
changes at most one assigned set and one capacity. The remaining
rank problem has the same form, so the same solver works throughout.
The only oracle calls to the graphic matroid use the bounded
reachability test from the face-independence construction.
-/

namespace ThinTrees.PackingAlgorithm
open MoveSearch Finset

variable {n m b R C q : ℕ} {G : Graph (n+1) m}

theorem forest_oracle (hg : G.trees.Nonempty) : Correct G.trees (CostLP.acyclic G) := by
  intro I
  rw [CostLP.acyclic_iff]
  constructor
  · intro hi
    obtain ⟨T,hT⟩ := hg
    have hc : G.Connects univ := by
      intro s hs
      obtain ⟨e,_,he⟩ := hT.1 _ hs
      exact ⟨e,mem_univ _,he⟩
    obtain ⟨U,hu,hsub,_⟩ := hi.extend (subset_univ _) hc
    exact ⟨U,hu,hsub⟩
  rintro ⟨U,hu,hsub⟩
  exact CostLP.Forest.mono hu.2 hsub

def extract (G : Graph (n+1) m) (S : Subsets m) :=
  (greedy (order S) ∅).run (CostLP.acyclic G)

lemma extract_rank (hg : G.trees.Nonempty) (S : Subsets m) :
    (extract G S).card = baseRank G.trees S := by
  simpa only [extract,rank,Plan.run_bind,Plan.run] using
    rank_correct (forest_oracle hg) hg G.trees_exchange S

lemma extract_sub (G : Graph (n+1) m) (S : Subsets m) :
    extract G S ⊆ S ∧ CostLP.Forest G (extract G S) := by
  have aux (l : List (Fin m)) (I : Subsets m) (h : CostLP.Forest G I) :
      let T := (greedy l I).run (CostLP.acyclic G)
      T ⊆ I ∪ l.toFinset ∧ CostLP.Forest G T := by
    induction l generalizing I with
    | nil => exact ⟨subset_union_left,h⟩
    | cons e l ih =>
      simp only [greedy,Plan.run,List.toFinset_cons]
      split
      · rename_i he
        obtain ⟨hs,hf⟩ := ih _ (CostLP.acyclic_iff.mp he)
        refine ⟨hs.trans ?_,hf⟩
        intro i hi
        simp only [mem_union,mem_insert] at hi ⊢
        tauto
      obtain ⟨hs,hf⟩ := ih _ h
      exact ⟨hs.trans (union_subset_union (Subset.refl _) (subset_insert _ _)),hf⟩
  simpa [extract,order] using aux (order S) ∅ (by intro e he; simp at he)

lemma extract_tree (hg : G.trees.Nonempty) (S : Subsets m) (hr : n ≤ baseRank G.trees S) :
    extract G S ∈ G.trees := by
  obtain ⟨T,ht,hsub⟩ := (forest_oracle hg _).mp
    (CostLP.acyclic_iff.mpr (extract_sub G S).2)
  have he : extract G S = T := eq_of_subset_of_card_le hsub
    (by rw [extract_rank hg,Frame.tree_card G ht]; exact hr)
  rw [he]; exact ht

abbrev Family (m b : ℕ) := Fin b → Subsets m

/-- A copy can be used by at most one of the b forests. Parallel copies of
the same edge have the same label and cannot occur in a single forest. -/
def Forests (G : Graph (n+1) m) (c : Fin m → ℕ) (V : Family m b) : Prop :=
  (∀ i, ∃ T ∈ G.trees, V i ⊆ T) ∧ ∀ e, (∑ j, mark (V j) e) ≤ c e

/-- The graphic matroid partition interface used in the tree packing
paragraph (Terao, Theorem 14). The oracle sees only the multiplicities,
the number of parts and an independence test. It need not provide a
minimizer of Edmonds' formula. Empty inputs require no oracle calls. -/
structure Partition (m R C q : ℕ) where
  run : ∀ b : ℕ, (Fin m → ℕ) → (Subsets m → Bool) → Family m b × ℕ
  spec : ∀ {n} {G : Graph (n+1) m}, G.trees.Nonempty →
    ∀ {b}, b ≤ R → ∀ {c : Fin m → ℕ}, (∀ e, c e ≤ C) →
      let A := run b c (CostLP.acyclic G)
      Forests G c A.1 ∧
        (∀ V : Family m b, Forests G c V → ∑ i, (V i).card ≤ ∑ i, (A.1 i).card) ∧
        A.2 ≤ (q+1)*b*m ∧ A.2 ≤ (∑ e, c e)*(b*((q+1)*b*m))

/-- When a partition implementation is supplied all packing calls use it.
The minimizer still gives a proof of the matroid union identity. Without
a separate partition implementation it also implements the search. -/
structure Optimizer (m R C q : ℕ) where
  plan : MinPlan m
  minimizes : Minimizes plan q ((R+C)*m)
  partition : Option (Partition m R C q) := none

def objective (G : Graph (n+1) m) (U : Family m b) (c : Fin m → ℕ) (S : Subsets m) : ℤ :=
  ((∑ i, (extract G (U i ∪ S)).card) + UnionRank.outside c S : ℕ)

variable {U : Family m b} {c : Fin m → ℕ} (o : Optimizer m R C q)

lemma objective_eq (hg : G.trees.Nonempty) (S : Subsets m) :
    objective G U c S = (UnionRank.value G.trees U c S : ℤ) := by
  simp [objective,extract_rank hg,UnionRank.value,UnionRank.total]

lemma objective_submodular (hg : G.trees.Nonempty) :
    Submodular (objective G U c) := by
  intro S D
  simp only [objective_eq hg]
  exact_mod_cast UnionRank.submod hg G.trees_exchange U c S D

lemma objective_range (hb : b ≤ R) (hc : ∀ i, c i ≤ C) (S : Subsets m) :
    |objective G U c S| ≤ ((R+C)*m : ℕ) := by
  have ht : (∑ i, (extract G (U i ∪ S)).card) ≤ R*m := by
    refine (sum_le_sum (g := fun _ => m) (fun i _ =>
      show (extract G (U i ∪ S)).card ≤ m by simpa using card_le_univ (extract G (U i ∪ S)))).trans ?_
    simpa using Nat.mul_le_mul_right m hb
  have ho : UnionRank.outside c S ≤ C*m := by
    refine (sum_le_sum (g := fun _ => C) (fun i _ =>
      show (if i ∈ S then 0 else c i) ≤ C by split; omega; exact hc i)).trans ?_
    simp [mul_comm]
  unfold objective
  rw [abs_of_nonneg (by positivity),add_mul]
  exact_mod_cast Nat.add_le_add ht ho

def feasible (o : Optimizer m R C q) (G : Graph (n+1) m) (U : Family m b) (c : Fin m → ℕ) :=
  decide (((b*n:ℕ):ℤ) ≤ objective G U c (o.plan.run (objective G U c)))

theorem feasible_iff (hg : G.trees.Nonempty) (hb : b ≤ R) (hc : ∀ i, c i ≤ C) :
    feasible o G U c = true ↔ UnionRank.Good G.trees U c n := by
  rw [feasible,decide_eq_true_eq]
  constructor
  · intro hh S
    have he := hh.trans (o.minimizes.correct _ (objective_submodular hg)
      (objective_range hb hc) S)
    rw [objective_eq hg] at he
    exact_mod_cast he
  intro hh
  rw [objective_eq hg]
  exact_mod_cast hh _

def costTest (o : Optimizer m R C q) (G : Graph (n+1) m) (U : Family m b) (c : Fin m → ℕ) :=
  (o.plan.cost (objective G U c) + 1)*b*m

theorem costTest_le (hg : G.trees.Nonempty) (hb : b ≤ R) (hc : ∀ i, c i ≤ C) :
    costTest o G U c ≤ (q+1)*b*m := by
  have h := o.minimizes.calls (objective G U c) (objective_submodular hg) (objective_range hb hc)
  unfold costTest
  gcongr

theorem extract_calls (G : Graph (n+1) m) (S : Subsets m) :
    (greedy (order S) ∅).cost (CostLP.acyclic G) ≤ m := by
  rw [greedy_calls]
  simpa [order] using card_le_univ S

end ThinTrees.PackingAlgorithm
