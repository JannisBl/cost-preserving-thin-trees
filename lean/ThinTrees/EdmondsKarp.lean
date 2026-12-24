module

public import ThinTrees.CostTimeCut
public import CslibFrontier.Algorithms.Lean.MaxFlow.EdmondsKarp

@[expose] public section

/-! # Integer closure cuts by CSLib Frontier's Edmonds–Karp algorithm

Sections 2.1 and 2.3 use the same directed network format for the
tight-set and density searches. Each ordered pair in the dense network
receives the sum of its original arc capacities. An arc with large binary
capacity stays a single summand. All minimum cuts transfer in both
directions, with no tie-breaking condition on the returned cut.
-/

namespace ThinTrees.CostLP.IntegerCut
open Finset
open ThinTrees.Closure (Node Arc Cut on source sink vertex edge network_size)
open Cslib.Algorithms.Lean.MaxFlow

namespace EK

variable {n m b : ℕ}

def number (n m : ℕ) : Node n m ≃ Fin (n+m+2) :=
  (Equiv.sumCongr finSumFinEquiv finTwoEquiv.symm).trans finSumFinEquiv

def matrix (H : Data n m) : Network (Node n m) where
  cap u v := ∑ i, if (H i).1 = u then
                    (if (H i).2.1 = v then (H i).2.2 else 0) else 0
  s := source
  t := sink

def dense (H : Data n m) := (matrix H).reindex (number n m)

theorem distinct (H : Data n m) : (dense H).s ≠ (dense H).t := by
  intro h
  have hh : (source : Node n m) = sink := (number n m).injective h
  cases hh

def side (C : Cut n m) := univ.filter fun u => on C u

def restrict (S : Finset (Node n m)) : Cut n m :=
  (univ.filter fun v => vertex v ∈ S, univ.filter fun e => edge e ∈ S)

def encode (C : Cut n m) := (side C).map (number n m).toEmbedding

def decode (S : Finset (Fin (n+m+2))) : Cut n m :=
  restrict (Network.cutOfReindex (number n m) S)

@[simp] theorem mem_side (C : Cut n m) (u) : u ∈ side C ↔ on C u = true := by
  simp [side]

theorem side_cut (H : Data n m) (C : Cut n m) : (matrix H).IsCut (side C) := by
  simp [Network.IsCut,matrix,source,sink,on]

theorem restrict_side (C : Cut n m) : restrict (side C) = C := by
  apply Prod.ext <;> ext <;> simp [restrict,vertex,edge,on]

theorem side_restrict {H : Data n m} {S : Finset (Node n m)}
    (hs : (matrix H).IsCut S) : side (restrict S) = S := by
  change source ∈ S ∧ sink ∉ S at hs
  ext u
  rcases u with (v|e)|(_|_)
  · rw [mem_side,on,decide_eq_true_eq]
    exact mem_filter_univ (p := fun i : Fin n => vertex i ∈ S) v
  · rw [mem_side,on,decide_eq_true_eq]
    exact mem_filter_univ (p := fun i : Fin m => edge i ∈ S) e
  · simpa [sink,on] using hs.2
  · simpa [source,on] using hs.1

theorem encode_cut (H : Data n m) (C : Cut n m) : (dense H).IsCut (encode C) := by
  simpa [encode,dense,Network.IsCut,Network.reindex,mem_map_equiv] using side_cut H C

theorem decode_encode (C : Cut n m) : decode (encode C) = C := by
  unfold decode
  rw [show Network.cutOfReindex (number n m) (encode C) = side C by
    ext u
    simp [encode,Network.cutOfReindex],restrict_side]

theorem encode_decode {H : Data n m} {S : Finset (Fin (n+m+2))}
    (h : (dense H).IsCut S) : encode (decode S) = S := by
  have hs := Network.isCut_cutOfReindex (number n m) (N := matrix H) h
  rw [encode,decode,side_restrict hs]
  ext x
  simp [Network.cutOfReindex,mem_map_equiv]

theorem total_capacity (H : Data n m) :
    (∑ u, ∑ v, (dense H).cap u v) = ∑ i, (H i).2.2 := by
  let e := (number n m).symm
  calc
    _ = ∑ u, ∑ v, (matrix H).cap (e u) v := by
      exact sum_congr rfl fun u _ => e.sum_comp ((matrix H).cap (e u))
    _ = ∑ u, ∑ v, (matrix H).cap u v := e.sum_comp fun u => ∑ v, (matrix H).cap u v
    _ = _ := by
      simp only [matrix]
      rw [Finset.sum_comm]
      conv_lhs =>
        enter [2,v]
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      simp [Finset.sum_ite_eq]

/-- Each labelled arc contributes its capacity precisely once if it
crosses the cut in the forward direction, including parallel arcs. -/
theorem capacity_eq (H : Data n m) (C : Cut n m) :
    (matrix H).cutCapacity (side C) = value H C := by
  simp only [Network.cutCapacity,matrix,value]
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2,v]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  simp [Finset.sum_ite_eq, Bool.not_eq_true, ite_and]

theorem decode_value {H : Data n m} {S : Finset (Fin (n+m+2))}
    (h : (dense H).IsCut S) : value H (decode S) = (dense H).cutCapacity S := by
  have hs := Network.isCut_cutOfReindex (number n m) (N := matrix H) h
  rw [← capacity_eq,decode,side_restrict hs]
  exact Network.cutCapacity_cutOfReindex _ _ _

theorem encode_value (H : Data n m) (C : Cut n m) :
    (dense H).cutCapacity (encode C) = value H C := by
  rw [← decode_value (encode_cut H C),decode_encode]

theorem minimum (H : Data n m) {S : Finset (Fin (n+m+2))}
    (h : (dense H).IsMinCut S) (C : Cut n m) : value H (decode S) ≤ value H C := by
  rw [decode_value h.1,← encode_value H C]
  exact h.2 _ (encode_cut H C)

theorem encode_minimum_iff (H : Data n m) (C : Cut n m) :
    (dense H).IsMinCut (encode C) ↔ ∀ D, value H C ≤ value H D := by
  constructor
  · intro h D
    simpa only [decode_encode] using minimum H h D
  · intro h
    refine ⟨encode_cut H C, fun S hS => ?_⟩
    rw [encode_value,← decode_value hS]
    exact h (decode S)

/-- Uniform bound for all partial sums in the dense conversion. -/
theorem partial_bound {H : Data n m} (hw : ∀ i, (H i).2.2 ≤ 2^b)
    (D : Finset (Arc n m)) (u v : Node n m) :
    (∑ i ∈ D, if (H i).1 = u then
        (if (H i).2.1 = v then (H i).2.2 else 0) else 0) ≤ 2^(3*n+3*m+b) := by
  calc
    _ ≤ ∑ _i ∈ D, 2^b := sum_le_sum fun i _ => by split_ifs <;> first | exact hw i | exact Nat.zero_le _
    _ = D.card * 2^b := by rw [sum_const,smul_eq_mul]
    _ ≤ 2^(3*n+3*m+b) := by
      rw [pow_add]
      have hd := card_le_univ D
      rw [(network_size n m).2] at hd
      exact Nat.mul_le_mul_right _ (hd.trans Nat.lt_two_pow_self.le)

theorem dense_bound {H : Data n m} (hw : ∀ i, (H i).2.2 ≤ 2^b) (u v) :
    (dense H).cap u v ≤ 2^(3*n+3*m+b) :=
  partial_bound hw univ ((number n m).symm u) ((number n m).symm v)

theorem residual_bits {H : Data n m} (hw : ∀ i, (H i).2.2 ≤ 2^b)
    (f : (dense H).Flow) (u v) :
    (f u v).size ≤ 3*n+3*m+b+1 ∧ (f.resCap u v).size ≤ 3*n+3*m+b+2 := by
  have hf := (f.le_cap u v).trans (dense_bound hw u v)
  have hr : f.resCap u v ≤ 2^(3*n+3*m+b+1) := by
    rw [Network.Flow.resCap,pow_succ,mul_two]
    exact Nat.add_le_add ((Nat.sub_le _ _).trans (dense_bound hw u v))
      ((f.le_cap v u).trans (dense_bound hw v u))
  exact ⟨(Nat.size_le_size hf).trans_eq Nat.size_pow,(Nat.size_le_size hr).trans_eq Nat.size_pow⟩

theorem active (H : Data n m) : (dense H).posArcs.card ≤ 3*n+3*m := by
  let arc (i : Arc n m) := (number n m (H i).1, number n m (H i).2.1)
  have hs : (dense H).posArcs ⊆ univ.image arc := by
    rintro ⟨u,v⟩ h
    have hp := (mem_filter.mp h).2.2
    by_contra he
    apply hp.ne'
    simp only [dense,Network.reindex,matrix]
    apply sum_eq_zero
    intro i _
    split
    · rename_i hu
      split
      · rename_i hv
        exact (he (mem_image.mpr ⟨i,mem_univ _,by simp [arc,hu,hv]⟩)).elim
      exact rfl
    exact rfl
  exact (card_le_card hs).trans (card_image_le.trans ((card_univ.trans (network_size n m).2).le))

theorem augmentations (H : Data n m) :
    (edmondsKarpDense (dense H)).augmentations ≤ (n+m+2)*(3*n+3*m) :=
  (edmondsKarpDense_correct (distinct H)).2.2.2.2.2.trans (Nat.mul_le_mul_left _ (active H))

/-- Charge a full pass over the original arcs for every dense entry,
the pullback to both shores, one unit per augmentation, and a bound
on the binary width of each residual capacity. -/
def work (H : Data n m) (b : ℕ) :=
  (n+m+2)^2 * Fintype.card (Arc n m) + (n+m+2+n+m) +
    (edmondsKarpDense (dense H)).augmentations + (3*n+3*m+b+2)

def budget (s : ℕ) :=
  (s+2)^2 * (3*s) + (s+2+s) + (s+2)*(3*s) + (3*s+s+2)

theorem budget_poly : Time.Poly budget := by
  change Time.Poly (fun s => budget s)
  unfold budget
  repeat' first | exact Time.Poly.id | exact Time.Poly.const _ | apply Time.Poly.add |
    apply Time.Poly.mul

theorem work_le (H : Data n m) (b : ℕ) : work H b ≤ budget (n+m+b) := by
  rw [work,budget,(network_size n m).2]
  have h := augmentations H
  have hk : 3*n+3*m ≤ 3*(n+m+b) := by omega
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) hk) (by omega))
      (h.trans (Nat.mul_le_mul (by omega) hk))) (by omega)

end EK

/-- The verified minimum-cut routine is applied to the dense integral
network. Its answer is read back in the original vertex and edge labels. -/
def edmondsKarp : Solver where
  solve H := EK.decode (edmondsKarpDense (EK.dense H)).cut
  minimum H D := EK.minimum H (edmondsKarpDense_correct (EK.distinct H)).2.1 D

end ThinTrees.CostLP.IntegerCut
