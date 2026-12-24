module

public import ThinTrees.SigningTimeAssign
public import ThinTrees.SigningTimeQuery

@[expose] public section

/-! # Finding the largest common packing and extracting its quotient trees -/

noncomputable section
namespace ThinTrees.Bundle
open Finset PackingAlgorithm

variable {n m b t q r : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  (Q : Bundle T b)

abbrev Solvers (Q : Bundle T b) (q : ℕ) := ∀ i, Optimizer (Q.ne i) t 1 q

lemma connected (hb : 1 ≤ b) (i : Fin Q.q) : (Q.H i).trees.Nonempty := by
  obtain ⟨f,hf⟩ := Q.packed i
  exact ⟨_,hf ⟨0,hb⟩⟩

lemma total_quotient : ∑ i, Q.ne i ≤ m*t := by
  simpa [Edge,Fintype.card_sigma] using Q.edge_count

variable (o : Q.Solvers q) (plus : Finset Q.Edge)

def capacity (i : Fin Q.q) := mark (Q.selected plus i)

lemma unit_cap (i : Fin Q.q) (e : Fin (Q.ne i)) : Q.capacity plus i e ≤ 1 := by
  unfold capacity mark
  split <;> simp

lemma total_cap (i : Fin Q.q) : ∑ e, Q.capacity plus i e ≤ m*t := by
  refine le_trans (sum_le_sum (fun e _ => Q.unit_cap plus i e)) ?_
  simpa using Q.quotient_le i

def packTest (r : ℕ) : Bool :=
  decide (∀ i, (testSize (o i) (Q.H i) r (Q.capacity plus i)).1 = true)

lemma cap_iff (hb : 1 ≤ b) :
    (∀ i, UnionRank.Good (Q.H i).trees (PackingAlgorithm.empty (Q.ne i) r)
      (Q.capacity plus i) (Q.nv i)) ↔ Q.Supports plus r := by
  unfold Supports
  apply forall_congr'
  intro i
  rw [criterion (Q.connected hb i)]
  simp_rw [Q.between_count]
  rfl

lemma packTest_iff (hb : 1 ≤ b) (hr : r ≤ t) :
    Q.packTest o plus r = true ↔ Q.Supports plus r := by
  rw [packTest,decide_eq_true_eq,← Q.cap_iff plus hb]
  exact forall_congr' fun i => (testSize_spec (o i) (Q.connected hb i) hr (Q.unit_cap plus i)).1

def largest := Nat.findGreatest (fun r => Q.packTest o plus r = true) (t/2)

lemma largest_spec (hb : 1 ≤ b) (hr : r ≤ t/2) (hs : Q.Supports plus r) :
    r ≤ Q.largest o plus ∧ Q.largest o plus ≤ t/2 ∧ Q.Supports plus (Q.largest o plus) := by
  have h : Q.packTest o plus r = true := (Q.packTest_iff o plus hb (by omega)).mpr hs
  have hu : Q.largest o plus ≤ t/2 := Nat.findGreatest_le _
  refine ⟨Nat.le_findGreatest hr h,hu,(Q.packTest_iff o plus hb (by omega)).mp ?_⟩
  exact Nat.findGreatest_spec (P := fun j => Q.packTest o plus j = true) hr h

/-- Count every quotient, even if the search short-circuits on a larger feasible r. -/
def scanCost := ∑ r ∈ range (t/2+1), ∑ i, (testSize (o i) (Q.H i) r (Q.capacity plus i)).2

theorem scanCost_le (hb : 1 ≤ b) :
    Q.scanCost o plus ≤ (t+1)*((q+1)*t*(m*t)) := by
  refine le_trans (sum_le_sum (g := fun _ => (q+1)*t*(m*t)) ?_) ?_
  · intro r hr
    have hrt : r ≤ t := by rw [mem_range] at hr; omega
    refine le_trans (sum_le_sum (fun i _ => (testSize_spec (o i) (Q.connected hb i)
      hrt (Q.unit_cap plus i)).2)) ?_
    rw [← mul_sum]
    have := Q.total_quotient
    gcongr
  simp only [sum_const,card_range,smul_eq_mul]
  gcongr
  omega

def quotientTrees (r : ℕ) (i : Fin Q.q) :=
  (compute (o i) (Q.H i) r (Q.capacity plus i)).1

def buildCost (r : ℕ) := ∑ i, (compute (o i) (Q.H i) r (Q.capacity plus i)).2

theorem trees_spec (hb : 1 ≤ b) (hr : r ≤ t) (hs : Q.Supports plus r) :
    (∀ i, Valid (Q.H i) (Q.capacity plus i) (Q.quotientTrees o plus r i)) ∧
    Q.buildCost o plus r ≤ (m*t)*(t*((q+1)*t*(m*t))) + t*(m*t) := by
  have hc i := compute_spec (o i) (Q.connected hb i) hr (Q.unit_cap plus i)
    ((Q.cap_iff plus hb).mpr hs i)
  refine ⟨fun i => (hc i).1,?_⟩
  refine le_trans (sum_le_sum fun i _ => (hc i).2) ?_
  rw [sum_add_distrib,← mul_sum]
  have htot := Q.total_quotient
  apply add_le_add _ (Nat.mul_le_mul hr htot)
  refine le_trans (sum_le_sum (g := fun i => (m*t)*(t*((q+1)*t*(Q.ne i)))) ?_) ?_
  · intro i _
    have := Q.total_cap plus i
    gcongr
  rw [← mul_sum,← mul_sum,← mul_sum]
  gcongr

end ThinTrees.Bundle
