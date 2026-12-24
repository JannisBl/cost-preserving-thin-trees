module

public import ThinTrees.SigningTimeExecution

@[expose] public section

/-! # Initial packing using just the floors and the split products

We run the capacitated graphic rank solver on each quotient. The cost
includes a charge for generating every copy, every rank minimization and
graphic independence query, and every call to the face test on gluing.
-/

noncomputable section
namespace ThinTrees.FaceAlgorithm.Initial
open Finset PackingAlgorithm MoveSearch Marginal

variable {n m r d q C : ℕ}

def solve (o : Optimizer d m C q) (c : Fin d → ℕ) :
    ∀ {r}, Graph r d → Family d m × ℕ
  | 0, _ => (PackingAlgorithm.empty d m,0)
  | _+1, H =>
    let res := compute o H m c
    (res.1,minimizations o H m c + res.2)

theorem solve_spec (o : Optimizer d m C q) (c : Fin d → ℕ) (H : Graph r d)
    (hg : H.trees.Nonempty) (hc : ∀ i, c i ≤ C)
    (h : ∀ k (p : Fin r → Fin (k+1)), Function.Surjective p →
      m*k ≤ ∑ e ∈ H.crossing p, c e) :
    let res := solve o c H
    (∀ i, res.1 i ∈ H.trees) ∧ (∀ e, (∑ j, mark (res.1 j) e) ≤ c e) ∧
    res.2 ≤ (∑ i, c i)*m + ((∑ i, c i)*(m*((q+1)*m*d)) + m*d) := by
  cases r with
  | zero =>
    obtain ⟨V,hv⟩ := hg
    have hv' : V = ∅ := by ext i; exact Fin.elim0 (H.src i)
    subst V
    exact ⟨fun _ => hv,fun i => Fin.elim0 (H.src i),Nat.zero_le _⟩
  | succ r =>
    obtain ⟨⟨ht,hu⟩,hw⟩ := compute_spec o hg le_rfl hc ((criterion hg).mpr h)
    exact ⟨ht,hu,Nat.add_le_add (minimizations_le o H m c) hw⟩

variable {G : Graph (n+1) m} {z : QVector m} (P : Product G (real z))

theorem edges : ∑ i, P.ne i ≤ m := by
  simpa [Fintype.card_sigma] using Fintype.card_le_of_injective P.label P.label.injective

theorem ne_le (i : Fin P.q) : P.ne i ≤ m :=
  (single_le_sum (f := P.ne) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans (edges P)

abbrev Solvers (q : ℕ) := ∀ i, Optimizer (P.ne i) m (2*m*n) q

def cap (i : Fin P.q) (e : Fin (P.ne i)) := capacity z (P.label ⟨i,e⟩)

lemma copy_count (hz : real z ∈ G.poly) :
    ∑ i, ∑ e, cap P i e ≤ 2*m*n := by
  have hh := P.generated hz
  simp only [Product.InitialRecord,Fintype.card_sigma,Fintype.card_fin,Fintype.sum_sigma] at hh
  simpa only [cap,capacity_eq hz] using hh

lemma cap_le (hz : real z ∈ G.poly) (i : Fin P.q) : ∑ e, cap P i e ≤ 2*m*n :=
  (single_le_sum (f := fun i => ∑ e, cap P i e) (fun _ _ => Nat.zero_le _)
    (mem_univ i)).trans (copy_count P hz)

variable (o : Solvers P q)

def part (i : Fin P.q) := solve (o i) (cap P i) (P.H i)

theorem part_spec (hz : real z ∈ G.poly) (i : Fin P.q) :
    (∀ j, (part P o i).1 j ∈ (P.H i).trees) ∧
    (∀ e, (∑ j, mark ((part P o i).1 j) e) ≤ cap P i e) ∧
    (part P o i).2 ≤ (∑ e, cap P i e)*m +
       ((∑ e, cap P i e)*(m*((q+1)*m*P.ne i)) + m*P.ne i) := by
  obtain ⟨_,T,hT,_⟩ := convexHull_nonempty_iff.mp ⟨_,P.feasible i⟩
  refine solve_spec (o i) (cap P i) (P.H i) ⟨T,hT⟩ (fun e =>
    (single_le_sum (f := cap P i) (fun _ _ => Nat.zero_le _) (mem_univ e)).trans
      (cap_le P hz i)) ?_
  simpa only [cap,capacity_eq hz] using P.capacity i

def labels (j : Fin m) := (univ.sigma (fun i => (part P o i).1 j)).map P.label

def plan (j : Fin m) := greedy (order (labels P o j)) ∅

variable {test : Subsets m → Bool}

theorem plan_spec (hz : real z ∈ G.poly) (ht : Correct (G.faceBases (real z)) test) (j : Fin m) :
    (plan P o j).run test ∈ G.faceBases (real z) ∧ (plan P o j).run test ⊆ labels P o j := by
  obtain ⟨U,hu,hs⟩ := P.glue (fun i => (part P o i).1 j) (fun i => (part_spec P o hz i).1 j)
  apply Bundle.scan_labels ht hu
  intro e he
  obtain ⟨i,f,hf,rfl⟩ := hs e he
  exact mem_map.mpr ⟨⟨i,f⟩,mem_sigma.mpr ⟨mem_univ _,hf⟩,rfl⟩

def pack (hz : real z ∈ G.poly) (ht : Correct (G.faceBases (real z)) test) :
    Pack G (real z) m := fun j => ⟨(plan P o j).run test,(plan_spec P o hz ht j).1⟩

theorem used (hz : real z ∈ G.poly) (ht : Correct (G.faceBases (real z)) test) (e : Fin m) :
    (pack P o hz ht).usage e ≤ capacity z e := by
  let V := fun j => (plan P o j).run test
  change (∑ j, mark (V j) e) ≤ capacity z e
  by_cases h : ∃ j, e ∈ V j
  · obtain ⟨j,hj⟩ := h
    obtain ⟨⟨i,f⟩,_,rfl⟩ := mem_map.mp ((plan_spec P o hz ht j).2 hj)
    refine le_trans (sum_le_sum ?_) ((part_spec P o hz i).2.1 f)
    intro b _
    by_cases he : P.label ⟨i,f⟩ ∈ V b
    · obtain ⟨a,ha,ha'⟩ := mem_map.mp ((plan_spec P o hz ht b).2 he)
      obtain rfl := P.label.injective ha'
      have hf := (mem_sigma.mp ha).2
      exact le_of_eq (by simp [mark,he,hf])
    simp [mark,he]
  push Not at h
  simp [mark,h]

def calls (test : Subsets m → Bool) :=
  m + (∑ i, ∑ e, cap P i e) + (∑ i, (part P o i).2) + ∑ j, (plan P o j).cost test

def bound (n m q : ℕ) :=
  m + 2*m*n + (2*m*n*m + (2*m*n*(m*((q+1)*m*m)) + m*m)) + m*m

theorem charges (hz : real z ∈ G.poly) (test : Subsets m → Bool) :
    calls P o test ≤ bound n m q := by
  have hh := copy_count P hz
  apply add_le_add
  · apply add_le_add (Nat.add_le_add_left hh _)
    refine le_trans (sum_le_sum fun i _ => (part_spec P o hz i).2.2) ?_
    rw [sum_add_distrib,← sum_mul,sum_add_distrib,← mul_sum]
    apply add_le_add (Nat.mul_le_mul_right _ hh)
    apply add_le_add _ (Nat.mul_le_mul_left _ (edges P))
    refine le_trans (sum_le_sum (g := fun i => (∑ e, cap P i e)*(m*((q+1)*m*m))) ?_) ?_
    · intro i _
      have := ne_le P i
      gcongr
    rw [← sum_mul]
    exact Nat.mul_le_mul_right _ hh
  refine le_trans (sum_le_sum (g := fun _ => m) ?_) (by simp)
  intro j _
  rw [plan,greedy_calls]
  simpa [order] using card_le_univ (labels P o j)

end ThinTrees.FaceAlgorithm.Initial
