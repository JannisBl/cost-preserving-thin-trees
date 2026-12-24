module

public import ThinTrees.MoveQueries
public import ThinTrees.Moves

@[expose] public section

/-! # Rank via greedy independence queries and the integer feasibility objective -/

namespace ThinTrees.MoveSearch

variable {m : ℕ} {B : Set (Subsets m)} {oracle : Subsets m → Bool}

/-- The oracle supplies independence decisions, never ranks. -/
def Correct (B : Set (Subsets m)) (oracle : Subsets m → Bool) : Prop :=
  ∀ I, oracle I = true ↔ I ∈ independentSets B

def greedy : List (Fin m) → Subsets m → IndependencePlan m (Subsets m)
  | [], I => .done I
  | e :: l, I => .ask (insert e I) (fun b => greedy l (if b then insert e I else I))

theorem greedy_calls (l : List (Fin m)) (I : Subsets m) :
    (greedy l I).cost oracle = l.length := by
  induction l generalizing I with
  | nil => rfl
  | cons e l ih => simp [greedy, Plan.cost, ih]

private theorem greedy_maximal (h : Correct B oracle) (l : List (Fin m)) (I : Subsets m)
    (hi : I ∈ independentSets B) :
    let T := (greedy l I).run oracle
    I ⊆ T ∧ T ⊆ I ∪ l.toFinset ∧ T ∈ independentSets B ∧
    ∀ e ∈ l, insert e T ∈ independentSets B → e ∈ T := by
  induction l generalizing I with
  | nil => simp [greedy, Plan.run, hi]
  | cons e l ih =>
    let J := if oracle (insert e I) then insert e I else I
    have hij : I ⊆ J := by unfold J; split <;> simp
    have hj : J ∈ independentSets B := by
      unfold J
      split
      · exact (h _).mp ‹_›
      exact hi
    obtain ⟨ht,hsub,hind,hmax⟩ := ih J hj
    refine ⟨hij.trans ht, hsub.trans ?_, hind, ?_⟩
    · intro f hf
      rcases Finset.mem_union.mp hf with hf|hf
      · unfold J at hf
        split at hf <;> simp_all only [List.toFinset_cons, Finset.mem_union,
          Finset.mem_insert] <;> tauto
      simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
      tauto
    · intro f hf hi'
      rcases List.mem_cons.mp hf with rfl | hf
      · obtain ⟨U,hu,hU⟩ := hi'
        have hok : oracle (insert f I) = true :=
          (h _).mpr ⟨U,hu,(Finset.insert_subset_insert f (hij.trans ht)).trans hU⟩
        exact ht (by simp [J,hok])
      exact hmax f hf hi'

def order (S : Subsets m) := S.sort (· ≤ ·)

def rank (S : Subsets m) : IndependencePlan m ℕ :=
  (greedy (order S) ∅).bind fun I => .done I.card

theorem rank_calls (S : Subsets m) : (rank S).cost oracle = S.card := by
  simp [rank, Plan.cost, greedy_calls, order]

theorem rank_correct (h : Correct B oracle) (hb : B.Nonempty) (hex : HasExchange B)
    (S : Subsets m) : (rank S).run oracle = baseRank B S := by
  let T := (greedy (order S) ∅).run oracle
  obtain ⟨A,ha⟩ := hb
  obtain ⟨_,hsub,hind,hmax⟩ := greedy_maximal h (order S) ∅ ⟨A,ha,Finset.empty_subset _⟩
  have hts : T ⊆ S := by simpa [order,T] using hsub
  obtain ⟨D,hd,hD⟩ := hind
  have hrt : T.card ≤ baseRank B T := by
    have := baseRank_le hd T
    rwa [Finset.inter_eq_right.mpr hD] at this
  obtain ⟨U,hu,ht,hs⟩ := baseRank_nested (B := B) ⟨A,ha⟩ hex hts
  have htu : T ⊆ U := by
    have he : U ∩ T = T := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
      (by rw [ht]; exact hrt)
    exact (Finset.inter_eq_right.mp he)
  have he : U ∩ S = T := by
    refine Finset.Subset.antisymm ?_ (Finset.subset_inter htu hts)
    intro e he
    obtain ⟨heU,heS⟩ := Finset.mem_inter.mp he
    exact hmax e (by simpa [order] using heS) ⟨U,hu,Finset.insert_subset heU htu⟩
  rw [he] at hs
  simpa only [rank,Plan.run_bind,Plan.run,T] using hs

/-- Integer objective k r(S) - v'(S). Naturals enforce nonnegativity of
each coordinate of the proposed vectors by construction. -/
def objective (k : ℕ) (v : Fin m → ℕ) (S : Subsets m) : IndependencePlan m ℤ :=
  (rank S).bind fun r => .done ((k : ℤ) * r - ∑ i ∈ S, (v i : ℤ))

def value (oracle : Subsets m → Bool) (k : ℕ) (v : Fin m → ℕ) (S : Subsets m) : ℤ :=
  (objective k v S).run oracle

theorem objective_calls (k : ℕ) (v : Fin m → ℕ) (S : Subsets m) :
    (objective k v S).cost oracle ≤ m := by
  simpa [objective, Plan.cost, rank_calls] using Finset.card_le_univ S

theorem value_eq (h : Correct B oracle) (hb : B.Nonempty) (hex : HasExchange B)
    (k : ℕ) (v : Fin m → ℕ) (S : Subsets m) :
    value oracle k v S = ((k * baseRank B S : ℕ) : ℤ) - ((∑ i ∈ S, v i : ℕ) : ℤ) := by
  simp [value, objective, rank_correct h hb hex, Plan.run]

theorem submodular (h : Correct B oracle) (hb : B.Nonempty) (hex : HasExchange B)
    (k : ℕ) (v : Fin m → ℕ) : Submodular (value oracle k v) := by
  intro S T
  simp only [value_eq h hb hex]
  have hr := Nat.mul_le_mul_left k (baseRank_submod hb hex S T)
  rw [Nat.mul_add,Nat.mul_add] at hr
  have hs : (∑ i ∈ S ∪ T, v i) + (∑ i ∈ S ∩ T, v i) =
      (∑ i ∈ S, v i) + ∑ i ∈ T, v i := Finset.sum_union_inter
  omega

theorem magnitude (h : Correct B oracle) (hb : B.Nonempty) (hex : HasExchange B)
    {k : ℕ} {v : Fin m → ℕ} (hv : ∀ e, v e ≤ k) (S : Subsets m) :
    |value oracle k v S| ≤ ((k*m : ℕ) : ℤ) := by
  obtain ⟨T,_,ht⟩ := baseRank_attained hb S
  have hr : baseRank B S ≤ m := by rw [← ht]; simpa using Finset.card_le_univ (T ∩ S)
  have hs : ∑ i ∈ S, v i ≤ k * m := by
    calc
      _ ≤ ∑ _ ∈ S, k := Finset.sum_le_sum fun _ _ => hv _
      _ = k * S.card := by simp [Nat.mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ (by simpa using Finset.card_le_univ S)
  rw [value_eq h hb hex, abs_le]
  have hk := Nat.mul_le_mul_left k hr
  omega

end ThinTrees.MoveSearch
