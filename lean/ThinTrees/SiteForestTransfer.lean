module

public import ThinTrees.SigningTimeAssign
public import ThinTrees.SiteSparse

@[expose] public section

/-! # Transfers up to the maximum forest union size

The first submodular minimum fixes the target cardinality. For each
available edge try each forest in order, retaining the least index
preserving that target. The last greedy scans extract the independent
sets. The counter charges each minimization in addition to all the
graphic independence tests needed to evaluate its rank objective.
-/

namespace ThinTrees.PackingAlgorithm.Partial
open MoveSearch Finset UnionRank

variable {n m b R C q z : ℕ} {G : Graph (n+1) m} {U : Family m b} {c : Fin m → ℕ}
  (o : Optimizer m R C q)

def best (G : Graph (n+1) m) (U : Family m b) (c : Fin m → ℕ) :=
  o.plan.run (objective G U c)

def target (G : Graph (n+1) m) (U : Family m b) (c : Fin m → ℕ) :=
  (objective G U c (best o G U c)).toNat

lemma target_eq (hg : G.trees.Nonempty) :
    target o G U c = value G.trees U c (best o G U c) := by
  rw [target,objective_eq hg,Int.toNat_natCast]

lemma target_iff (hg : G.trees.Nonempty) (hb : b ≤ R) (hc : ∀ i, c i ≤ C) :
    z ≤ target o G U c ↔ AtLeast G.trees U c z := by
  rw [target_eq o hg]
  constructor
  · intro hz S
    have h := o.minimizes.correct (objective G U c) (objective_submodular hg)
      (objective_range hb hc) S
    rw [objective_eq hg,objective_eq hg] at h
    exact hz.trans (by exact_mod_cast h)
  exact fun h => h _

def options (G : Graph (n+1) m) (z : ℕ) (U : Family m b) (c : Fin m → ℕ) (e : Fin m) :=
  univ.filter fun i => z ≤ target o G (push U i e) (takeOne c e)

def fill (G : Graph (n+1) m) (z : ℕ) : ℕ → Family m b → (Fin m → ℕ) → Family m b × ℕ
  | 0, U, _ => (U,0)
  | k+1, U, c =>
    if h : (remaining c).Nonempty then
      let e := (remaining c).min' h
      let cost := b + testBatch o G U c e
      if hi : (options o G z U c e).Nonempty then
        let i := (options o G z U c e).min' hi
        let next := fill G z k (push U i e) (takeOne c e)
        (next.1,cost + next.2)
      else (U,cost)
    else (U,0)

theorem fill_spec (hg : G.trees.Nonempty) (hb : b ≤ R) (hb' : 0 < b)
    (k : ℕ) (hc : ∀ i, c i ≤ C) (hk : ∑ i, c i ≤ k) (h : AtLeast G.trees U c z) :
    let out := fill o G z k U c
    z ≤ ∑ i, baseRank G.trees (out.1 i) ∧
      (∀ e, (∑ i, mark (out.1 i) e) ≤ (∑ i, mark (U i) e) + c e) ∧
      out.2 ≤ k*(b+b*((q+1)*b*m)) := by
  induction k generalizing U c with
  | zero =>
    have hz : c = 0 := funext fun i => Nat.eq_zero_of_le_zero
      ((single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hk)
    subst c
    exact ⟨by simpa [UnionRank.value,total,outside,fill] using h ∅,
      fun e => by simp [fill],Nat.zero_le _⟩
  | succ k ih =>
    by_cases hn : (remaining c).Nonempty
    · let e := (remaining c).min' hn
      have he : 0 < c e := (mem_filter.mp (min'_mem _ hn)).2
      have hc' := take_bound hc e
      have hs : (options o G z U c e).Nonempty := by
        obtain ⟨i,hi⟩ := transfer_to hg G.trees_exchange h hb' he
        exact ⟨i,mem_filter.mpr ⟨mem_univ _,(target_iff o hg hb hc').mpr hi⟩⟩
      let i := (options o G z U c e).min' hs
      have hi : i ∈ options o G z U c e := min'_mem _ _
      have hn' := (target_iff o hg hb hc').mp (mem_filter.mp hi).2
      have hk' : ∑ i, takeOne c e i ≤ k := by have := take_sum he; omega
      obtain ⟨hr,hu,ht⟩ := ih hc' hk' hn'
      have hcost : testBatch o G U c e ≤ b*((q+1)*b*m) := by
        refine (sum_le_sum (fun j _ => costTest_le (U := push U j e) o hg hb hc')).trans ?_
        simp
      rw [fill,dite_eq_left hn]
      dsimp only
      rw [dite_eq_left hs]
      refine ⟨hr,fun d => (hu d).trans (use_bound U i d he),?_⟩
      rw [Nat.succ_mul,add_comm (k*_)]
      exact add_le_add (Nat.add_le_add_left hcost _) ht
    have hz : c = 0 := by
      ext i
      exact Nat.eq_zero_of_not_pos fun h => hn ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    rw [fill,dite_eq_right hn]
    subst c
    exact ⟨by simpa [UnionRank.value,total,outside] using h ∅,fun e => by simp,Nat.zero_le _⟩

def byTransfer (G : Graph (n+1) m) (b : ℕ) (c : Fin m → ℕ) : Family m b × ℕ :=
  let z := target o G (empty m b) c
  let out := fill o G z (∑ i, c i) (empty m b) c
  (fun i => PackingAlgorithm.extract G (out.1 i),
    1 + costTest o G (empty m b) c + out.2 + b*m)

def quota (m b q : ℕ) := 1 + (q+1)*b*m + m*(b+b*((q+1)*b*m)) + b*m

theorem byTransfer_spec (hg : G.trees.Nonempty) (hb : b ≤ R) (hb' : 0 < b)
    (hc : ∀ i, c i ≤ C) (hsize : ∑ i, c i ≤ m) :
    let A := byTransfer o G b c
    (∀ i, ∃ T ∈ G.trees, A.1 i ⊆ T) ∧ (∀ e, ∑ j, mark (A.1 j) e ≤ c e) ∧
      target o G (empty m b) c ≤ ∑ i, (A.1 i).card ∧ A.2 ≤ quota m b q := by
  let z := target o G (empty m b) c
  have ht : AtLeast G.trees (empty m b) c z := (target_iff o hg hb hc).mp le_rfl
  obtain ⟨hr,hu,hq⟩ := fill_spec o hg hb hb' _ hc le_rfl ht
  let out := fill o G z (∑ i,c i) (empty m b) c
  refine ⟨fun i => (forest_oracle hg _).mp
    (CostLP.acyclic_iff.mpr (extract_sub G (out.1 i)).2),fun d => ?_,?_,?_⟩
  · have hle : (∑ j, mark (out.1 j) d) ≤ c d := by simpa [empty,mark] using hu d
    refine le_trans (sum_le_sum fun j _ => ?_) hle
    change mark (PackingAlgorithm.extract G (out.1 j)) d ≤ mark (out.1 j) d
    by_cases he : d ∈ PackingAlgorithm.extract G (out.1 j)
    · exact le_of_eq (by simp [mark,he,(extract_sub G (out.1 j)).1 he])
    simp [mark,he]
  · simpa only [byTransfer,extract_rank hg] using hr
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left (costTest_le o hg hb hc) _)
    (hq.trans (Nat.mul_le_mul_right _ hsize))) _

/-- Use the supplied maximum partition directly, including for sparse
quotients. The rank minimizer and transfer argument below are needed only
in the proof of the target cardinality when this option is selected. -/
def pack (G : Graph (n+1) m) (b : ℕ) (c : Fin m → ℕ) : Family m b × ℕ :=
  match o.partition with
  | some P => P.run b c (CostLP.acyclic G)
  | none => byTransfer o G b c

theorem pack_spec (hg : G.trees.Nonempty) (hb : b ≤ R) (hb' : 0 < b)
    (hc : ∀ i, c i ≤ C) (hsize : ∑ i, c i ≤ m) :
    let A := pack o G b c
    (∀ i, ∃ T ∈ G.trees, A.1 i ⊆ T) ∧ (∀ e, ∑ j, mark (A.1 j) e ≤ c e) ∧
      target o G (empty m b) c ≤ ∑ i, (A.1 i).card ∧ A.2 ≤ quota m b q := by
  have aux := byTransfer_spec o hg hb hb' hc hsize
  unfold pack
  cases o.partition with
  | none => exact aux
  | some P =>
    obtain ⟨hf,hm,hq,_⟩ := P.spec hg hb hc
    refine ⟨hf.1,hf.2,aux.2.2.1.trans (hm _ ⟨aux.1,aux.2.1⟩),hq.trans ?_⟩
    unfold quota
    omega

end ThinTrees.PackingAlgorithm.Partial
