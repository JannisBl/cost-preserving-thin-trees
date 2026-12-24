module

public import ThinTrees.PartitionRank
public import ThinTrees.PartitionOracle

@[expose] public section

/-! # Simulating the maximum forest transfer algorithm

Use the restricted rank oracle for both the initial minimum and each
candidate transfer. At every step the set of feasible destinations is
unchanged, so taking its least member reproduces the original algorithm.
-/

namespace ThinTrees.PackingAlgorithm.Partial.Sim
open MoveSearch Finset UnionRank

variable {n m b R C q : ℕ} {G : Graph (n+1) m} {P : Subsets m} {c : Fin m → ℕ}
    {U : Family m b} {oracle : Subsets m → Bool} (o : Optimizer m R C q)

def targetPlan (P : Subsets m) (U : Family m b) (c : Fin m → ℕ) : IndependencePlan m ℕ :=
  (o.plan.translate (evaluate P U c)).bind fun S =>
    (evaluate P U c S).bind fun v => .done v.toNat

theorem target_spec (hg : G.trees.Nonempty) (hb : b ≤ R) (hc : ∀ i, c i ≤ C)
    (h : ∀ I ⊆ P, oracle I = CostLP.acyclic G I) (hu : ∀ i, U i ⊆ P)
    (hp : remaining c ⊆ P) :
    (targetPlan o P U c).run oracle = Partial.target o G U c ∧
    (targetPlan o P U c).cost oracle ≤ (q+1)*(b*m) := by
  have he : (fun S => (evaluate P U c S).run oracle) = restricted G P U c :=
    funext fun S => (evaluate_spec h hu c S).1
  constructor
  · simp only [targetPlan,Plan.run_bind,Plan.run_translate,Plan.run,he]
    rw [(evaluate_spec h hu c _).1]
    exact restricted_target o hg hb hc hp
  · have hc' := Plan.cost_translate (evaluate P U c) o.plan oracle (b*m)
      (fun S => (evaluate_spec h hu c S).2)
    rw [he] at hc'
    have ht := o.minimizes.calls (restricted G P U c) (submodular hg) (restricted_range hb hc)
    simp only [targetPlan,Plan.cost_bind,Plan.cost,add_zero,Nat.succ_mul]
    exact Nat.add_le_add (hc'.trans (Nat.mul_le_mul_right _ ht)) (evaluate_spec h hu c _).2

def destinations (P : Subsets m) (z : ℕ) (U : Family m b) (c : Fin m → ℕ) (e : Fin m) :
    IndependencePlan m (Finset (Fin b)) :=
  (collect (fun i => targetPlan o P (push U i e) (takeOne c e)) 0).bind fun t =>
    .done (univ.filter fun i => z ≤ t i)

theorem destinations_spec (hg : G.trees.Nonempty) (hb : b ≤ R) (hc : ∀ i, c i ≤ C)
    (h : ∀ I ⊆ P, oracle I = CostLP.acyclic G I) (hu : ∀ i, U i ⊆ P)
    (hp : remaining c ⊆ P) (z : ℕ) {e : Fin m} (he : e ∈ remaining c) :
    (destinations o P z U c e).run oracle = Partial.options o G z U c e ∧
    (destinations o P z U c e).cost oracle ≤ b*((q+1)*(b*m)) := by
  have ht (i : Fin b) := target_spec o hg hb (take_bound hc e) h
    (push_subset hu i (hp he)) (take_subset hp e)
  obtain ⟨hr,hc'⟩ := collect_spec (fun i => targetPlan o P (push U i e) (takeOne c e)) 0
    (fun i => (ht i).2)
  have hs := hr.trans (funext fun i => (ht i).1)
  simp only [destinations,Plan.run_bind,Plan.run,Plan.cost_bind,Plan.cost,add_zero,hs]
  exact ⟨rfl,hc'⟩

def fillPlan (P : Subsets m) (z : ℕ) :
    ℕ → Family m b → (Fin m → ℕ) → IndependencePlan m (Family m b)
  | 0, U, _ => .done U
  | k+1, U, c =>
    if h : (remaining c).Nonempty then
      let e := (remaining c).min' h
      (destinations o P z U c e).bind fun D =>
        if hi : D.Nonempty then fillPlan P z k (push U (D.min' hi) e) (takeOne c e)
        else .done U
    else .done U

theorem fill_spec (hg : G.trees.Nonempty) (hb : b ≤ R)
    (h : ∀ I ⊆ P, oracle I = CostLP.acyclic G I) (z k : ℕ)
    (hc : ∀ i, c i ≤ C) (hu : ∀ i, U i ⊆ P) (hp : remaining c ⊆ P) :
    (fillPlan o P z k U c).run oracle = (Partial.fill o G z k U c).1 ∧
      (∀ i, (Partial.fill o G z k U c).1 i ⊆ P) ∧
      (fillPlan o P z k U c).cost oracle ≤ k*(b*((q+1)*(b*m))) := by
  induction k generalizing U c with
  | zero => exact ⟨rfl,hu,Nat.zero_le _⟩
  | succ k ih =>
    by_cases hn : (remaining c).Nonempty
    · simp only [fillPlan,Partial.fill,dite_eq_left hn,Plan.run_bind,Plan.cost_bind]
      set e := (remaining c).min' hn
      have he : e ∈ remaining c := min'_mem _ _
      obtain ⟨hr,hcost⟩ := destinations_spec o hg hb hc h hu hp z he
      rw [hr]
      rw [Nat.succ_mul,add_comm (k*_)]
      by_cases hd : (Partial.options o G z U c e).Nonempty
      · simp only [dite_eq_left hd]
        let i := (Partial.options o G z U c e).min' hd
        obtain ⟨hr',hu',hc'⟩ := ih (take_bound hc e) (push_subset hu i (hp he)) (take_subset hp e)
        exact ⟨hr',hu',Nat.add_le_add hcost hc'⟩
      · simp only [dite_eq_right hd]
        exact ⟨rfl,hu,Nat.add_le_add hcost (Nat.zero_le _)⟩
    · simp only [fillPlan,Partial.fill,dite_eq_right hn]
      exact ⟨rfl,hu,Nat.zero_le _⟩

def transfer (b : ℕ) (c : Fin m → ℕ) : IndependencePlan m (Family m b) :=
  let P := remaining c
  (targetPlan o P (empty m b) c).bind fun z =>
    (fillPlan o P z (∑ i, c i) (empty m b) c).bind extractAll

theorem transfer_spec (hg : G.trees.Nonempty) (hb : b ≤ R) (hc : ∀ i, c i ≤ C)
    (h : ∀ I ⊆ remaining c, oracle I = CostLP.acyclic G I) :
    (transfer o b c).run oracle = (Partial.byTransfer o G b c).1 ∧
    (transfer o b c).cost oracle ≤
      (q+1)*(b*m) + ((∑ i, c i)*(b*((q+1)*(b*m))) + b*m) := by
  have hu : ∀ i, empty m b i ⊆ remaining c := fun _ => empty_subset _
  obtain ⟨ht,htc⟩ := target_spec o hg hb hc h hu (Subset.refl _)
  obtain ⟨hf,hp,hfc⟩ := fill_spec o hg hb h (Partial.target o G (empty m b) c)
    (∑ i, c i) hc hu (Subset.refl _)
  obtain ⟨he,hec⟩ := extract_spec h hp
  simp only [transfer,Plan.run_bind,Plan.cost_bind,ht,hf]
  exact ⟨he,Nat.add_le_add htc (Nat.add_le_add hfc hec)⟩

end ThinTrees.PackingAlgorithm.Partial.Sim
