module

public import ThinTrees.SigningTimeRank

@[expose] public section

/-! # Deterministic assignment of the available edge copies

Each step transfers the least available edge to the first index
preserving the rank criterion. The output of a transfer is still a
family of allowed sets. A single greedy pass in each member then
extracts the trees. The bound counts graphic independence tests.
-/

namespace ThinTrees.PackingAlgorithm
open MoveSearch Finset UnionRank

variable {n m b R C q : ℕ} {G : Graph (n+1) m} {U : Family m b} {c : Fin m → ℕ}
  (o : Optimizer m R C q)

def choices (G : Graph (n+1) m) (U : Family m b) (c : Fin m → ℕ) (e : Fin m) :=
  univ.filter fun i => feasible o G (push U i e) (takeOne c e)

def testBatch (G : Graph (n+1) m) (U : Family m b) (c : Fin m → ℕ) (e : Fin m) :=
  ∑ i, costTest o G (push U i e) (takeOne c e)

def remaining (c : Fin m → ℕ) := univ.filter fun e => 0 < c e

def fill (G : Graph (n+1) m) : ℕ → Family m b → (Fin m → ℕ) → Family m b × ℕ
  | 0, U, _ => (U,0)
  | k+1, U, c =>
    if h : (remaining c).Nonempty then
      let e := (remaining c).min' h
      let cost := testBatch o G U c e
      if hi : (choices o G U c e).Nonempty then
        let i := (choices o G U c e).min' hi
        let next := fill G k (push U i e) (takeOne c e)
        (next.1,cost + next.2)
      else (U,cost)
    else (U,0)

lemma take_bound (hc : ∀ i, c i ≤ C) (e i : Fin m) : takeOne c e i ≤ C := by
  unfold takeOne
  by_cases hi : i = e
  · subst i; rw [Function.update_self]; exact (Nat.sub_le _ _).trans (hc _)
  rw [Function.update_of_ne hi]
  exact hc _

lemma take_sum {e : Fin m} (he : 0 < c e) :
    (∑ i, takeOne c e i) + 1 = ∑ i, c i := by
  have h := transfer_sum (fun _ : Fin m => fun a : ℕ => a) c e (c e - 1)
  unfold takeOne
  omega

lemma full_rank (hg : G.trees.Nonempty) (h : Good G.trees U 0 n) :
    ∀ i, n ≤ baseRank G.trees (U i) := by
  have hl : b*n ≤ ∑ i, baseRank G.trees (U i) := by
    simpa [UnionRank.value,total,outside] using h ∅
  have hs (i : Fin b) : baseRank G.trees (U i) ≤ n := by
    obtain ⟨T,ht,he⟩ := baseRank_attained hg (U i)
    rw [← he,← Frame.tree_card G ht]
    exact card_le_card inter_subset_left
  intro i
  by_contra! hlt
  have hh := sum_lt_sum (s := univ) (fun j _ => hs j) ⟨i,mem_univ _,hlt⟩
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hh
  exact hh.not_ge hl

theorem fill_spec (hg : G.trees.Nonempty) (hb : b ≤ R) (hb' : 0 < b)
    (k : ℕ) (hc : ∀ i, c i ≤ C) (hk : ∑ i, c i ≤ k) (h : Good G.trees U c n) :
    let out := fill o G k U c
    (∀ i, n ≤ baseRank G.trees (out.1 i)) ∧
      (∀ e, (∑ i, mark (out.1 i) e) ≤ (∑ i, mark (U i) e) + c e) ∧
      out.2 ≤ k*(b*((q+1)*b*m)) := by
  induction k generalizing U c with
  | zero =>
    have hz : c = 0 := funext fun i => Nat.eq_zero_of_le_zero
      ((single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hk)
    subst c
    exact ⟨full_rank hg h,fun e => by simp [fill],Nat.zero_le _⟩
  | succ k ih =>
    by_cases hn : (remaining c).Nonempty
    · let e := (remaining c).min' hn
      have he : 0 < c e := (mem_filter.mp (min'_mem _ hn)).2
      have hc' := take_bound hc e
      have hs : (choices o G U c e).Nonempty := by
        obtain ⟨i,hi⟩ := transfer hg G.trees_exchange h hb' he
        exact ⟨i,mem_filter.mpr ⟨mem_univ _,(feasible_iff o hg hb hc').mpr hi⟩⟩
      let i := (choices o G U c e).min' hs
      have hi : i ∈ choices o G U c e := min'_mem _ _
      have hn' := (feasible_iff o hg hb hc').mp (mem_filter.mp hi).2
      have hk' : ∑ i, takeOne c e i ≤ k := by have := take_sum he; omega
      obtain ⟨hr,hu,ht⟩ := ih hc' hk' hn'
      have hcost : testBatch o G U c e ≤ b*((q+1)*b*m) := by
        refine (sum_le_sum (fun j _ => costTest_le (U := push U j e) o hg hb hc')).trans ?_
        simp
      rw [fill,dite_eq_left hn]
      dsimp only
      rw [dite_eq_left hs]
      refine ⟨hr,fun d => (hu d).trans (use_bound U i d he),?_⟩
      rw [Nat.succ_mul,add_comm (k*(_*_))]
      exact add_le_add hcost ht
    have hz : c = 0 := by
      ext i
      exact Nat.eq_zero_of_not_pos fun h => hn ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    rw [fill,dite_eq_right hn]
    subst c
    exact ⟨full_rank hg h,fun e => by simp,Nat.zero_le _⟩

def empty (m b : ℕ) : Family m b := fun _ => ∅

def byTransfer (G : Graph (n+1) m) (b : ℕ) (c : Fin m → ℕ) : Family m b × ℕ :=
  if b = 0 then (empty m b,0) else
  let out := fill o G (∑ i, c i) (empty m b) c
  (fun i => extract G (out.1 i),out.2 + b*m)

def Valid (G : Graph (n+1) m) (c : Fin m → ℕ) (V : Family m b) :=
  (∀ i, V i ∈ G.trees) ∧ ∀ d, (∑ j, mark (V j) d) ≤ c d

theorem byTransfer_spec (hg : G.trees.Nonempty) (hb : b ≤ R) (hc : ∀ i, c i ≤ C)
    (h : Good G.trees (empty m b) c n) :
    Valid G c (byTransfer o G b c).1 ∧
      (byTransfer o G b c).2 ≤ (∑ i, c i)*(b*((q+1)*b*m)) + b*m := by
  by_cases hz : b = 0
  · subst b
    exact ⟨⟨fun i => Fin.elim0 i,fun d => by simp⟩,by simp [byTransfer]⟩
  rw [byTransfer,ite_eq_right hz]
  obtain ⟨hr,hu,hq⟩ := fill_spec o hg hb (Nat.pos_of_ne_zero hz) _ hc le_rfl h
  refine ⟨⟨fun i => extract_tree hg _ (hr i),fun d => ?_⟩,Nat.add_le_add_right hq _⟩
  let out := fill o G (∑ i,c i) (empty m b) c
  have hle : (∑ j, mark (out.1 j) d) ≤ c d := by simpa [empty,mark] using hu d
  refine le_trans (sum_le_sum fun j _ => ?_) hle
  change mark (extract G (out.1 j)) d ≤ mark (out.1 j) d
  by_cases he : d ∈ extract G (out.1 j)
  · exact le_of_eq (by simp [mark,he,(extract_sub G (out.1 j)).1 he])
  simp [mark,he]

lemma criterion (hg : G.trees.Nonempty) :
    Good G.trees (empty m b) c n ↔
      ∀ k (part : Fin (n+1) → Fin (k+1)), Function.Surjective part →
        b*k ≤ ∑ e ∈ G.crossing part, c e := by
  constructor
  · intro h k part hs
    by_cases hb : b = 0
    · simp [hb]
    obtain ⟨V,hv,hcap⟩ := UnionRank.assign hg G.trees_exchange (fun T h => Frame.tree_card G h)
      (Nat.pos_of_ne_zero hb) _ _ h
    calc
      _ = ∑ _j : Fin b, k := by simp
      _ ≤ ∑ j, ∑ e ∈ G.crossing part, mark (V j) e :=
        sum_le_sum fun j _ => by rw [sum_mark]; exact G.partition_tree (hv j) part hs
      _ ≤ _ := by
        rw [sum_comm]
        exact sum_le_sum fun i _ => by simpa [empty,mark] using hcap i
  intro hp S
  obtain ⟨k,p,hu,hs,he⟩ := component_partition hg S
  have hlo : b*k ≤ outside c S := by
    refine (hp k p hu).trans ?_
    unfold outside
    rw [show (∑ e, if e ∈ S then 0 else c e) = ∑ e ∈ Sᶜ, c e by
      rw [show Sᶜ = univ.filter (fun e => e ∉ S) by ext; simp, sum_filter]; simp]
    exact sum_le_sum_of_subset hs
  simp only [UnionRank.value,total,empty,empty_union,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  conv_lhs => rw [← he,mul_add]
  exact Nat.add_le_add_left hlo _

/-- A maximum partition contains b spanning trees precisely when its
size is b times the graphic rank. This argument uses no tie breaking. -/
theorem Forests.full {V : Family m b} (hv : Forests G c V)
    (h : b*n ≤ ∑ i, (V i).card) : Valid G c V := by
  have hle (i) : (V i).card ≤ n := by
    obtain ⟨T,ht,hs⟩ := hv.1 i
    exact (card_le_card hs).trans_eq (Frame.tree_card G ht)
  refine ⟨fun i => ?_,hv.2⟩
  obtain ⟨T,ht,hs⟩ := hv.1 i
  suffices n ≤ (V i).card by
    rwa [eq_of_subset_of_card_le hs ((Frame.tree_card G ht).le.trans this)]
  by_contra! hlt
  have hh := sum_lt_sum (s := univ) (fun j _ => hle j) ⟨i,mem_univ _,hlt⟩
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hh
  exact hh.not_ge h

theorem Valid.good {V : Family m b} (hv : Valid G c V) (hg : G.trees.Nonempty) :
    Good G.trees (empty m b) c n := by
  apply (criterion hg).mpr
  intro k part hs
  calc
    _ = ∑ _j : Fin b, k := by simp
    _ ≤ ∑ j, ∑ e ∈ G.crossing part, mark (V j) e :=
      sum_le_sum fun j _ => by rw [sum_mark]; exact G.partition_tree (hv.1 j) part hs
    _ ≤ _ := by
      rw [sum_comm]
      exact sum_le_sum fun e _ => hv.2 e

theorem Partition.enough (P : Partition m R C q) (hg : G.trees.Nonempty)
    (hb : b ≤ R) (hc : ∀ i, c i ≤ C) :
    (b*n ≤ ∑ i, ((P.run b c (CostLP.acyclic G)).1 i).card) ↔
      Good G.trees (empty m b) c n := by
  obtain ⟨hv,hm,_⟩ := P.spec hg hb hc
  refine ⟨fun h => (hv.full h).good hg, fun h => ?_⟩
  by_cases hz : b = 0
  · simp [hz]
  obtain ⟨V,ht,hcap⟩ := UnionRank.assign hg G.trees_exchange (fun T h => Frame.tree_card G h)
    (Nat.pos_of_ne_zero hz) _ _ h
  have hf : Forests G c V := ⟨fun i => ⟨_,ht i,Subset.refl _⟩,
    fun e => by simpa [empty,mark] using hcap e⟩
  refine le_trans ?_ (hm V hf)
  simp [fun i => Frame.tree_card G (ht i)]

def compute (G : Graph (n+1) m) (b : ℕ) (c : Fin m → ℕ) : Family m b × ℕ :=
  match o.partition with
  | some P => P.run b c (CostLP.acyclic G)
  | none => byTransfer o G b c

theorem compute_spec (hg : G.trees.Nonempty) (hb : b ≤ R) (hc : ∀ i, c i ≤ C)
    (h : Good G.trees (empty m b) c n) :
    Valid G c (compute o G b c).1 ∧
      (compute o G b c).2 ≤ (∑ i, c i)*(b*((q+1)*b*m)) + b*m := by
  unfold compute
  cases o.partition with
  | none => exact byTransfer_spec o hg hb hc h
  | some P =>
    obtain ⟨hv,_,_,hq⟩ := P.spec hg hb hc
    exact ⟨hv.full ((P.enough hg hb hc).mpr h),hq.trans (Nat.le_add_right _ _)⟩

def testSize (G : Graph (n+1) m) (b : ℕ) (c : Fin m → ℕ) : Bool × ℕ :=
  match o.partition with
  | some P =>
    let A := P.run b c (CostLP.acyclic G)
    (decide (b*n ≤ ∑ i, (A.1 i).card), A.2)
  | none => (feasible o G (empty m b) c, costTest o G (empty m b) c)

theorem testSize_spec (hg : G.trees.Nonempty) (hb : b ≤ R) (hc : ∀ i, c i ≤ C) :
    ((testSize o G b c).1 = true ↔ Good G.trees (empty m b) c n) ∧
      (testSize o G b c).2 ≤ (q+1)*b*m := by
  unfold testSize
  cases o.partition with
  | none => exact ⟨feasible_iff o hg hb hc, costTest_le o hg hb hc⟩
  | some P =>
    exact ⟨decide_eq_true_iff.trans (P.enough hg hb hc),(P.spec hg hb hc).2.2.1⟩

end ThinTrees.PackingAlgorithm
