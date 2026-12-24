module

public import ThinTrees.CostTimeCut

@[expose] public section

/-! # The forced-pair closure test with integer capacities, Section 2.3

Write the prescribed rate as a/b. Multiplication by b gives edge weight b
and vertex cost a. The penalty for an implication or a forced vertex is
strictly greater than the sum of all these weights.
-/

namespace ThinTrees.Site.DenseSearch
open Finset Closure CostLP

variable {n m a b k : ℕ} {G : Graph n m} {q : ℝ}

def penalty (n m a b : ℕ) := b*m + a*n + b

def network (G : Graph n m) (a b : ℕ) (S : Finset (Fin n)) (u v : Fin n) :
    IntegerCut.Data n m :=
  let h := penalty n m a b
  fun
  | .inl (.inl e) => (source,edge e,b)
  | .inl (.inr w) => (vertex w,sink,a)
  | .inr (.inl (.inl e)) => (edge e,vertex (G.src e),h)
  | .inr (.inl (.inr e)) => (edge e,vertex (G.dst e),h)
  | .inr (.inr (.inl w)) => (source,vertex w,if w ∈ ({u,v} : Finset _) then h else 0)
  | .inr (.inr (.inr w)) => (vertex w,sink,if w ∈ Sᶜ then h else 0)

theorem network_cost (eq : (b:ℝ)*q = a) (S : Finset (Fin n)) (u v : Fin n)
    (C : Cut n m) : (b:ℝ) * (pair G q S u v).cost C =
      IntegerCut.value (network G a b S u v) C := by
  let H := pair G q S u v
  have he : (b:ℝ) * H.big = penalty n m a b := by
    simp only [H,Network.big,pair,penalty,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_add,Nat.cast_mul,mul_one,mul_add,← mul_assoc,eq]
  have arc (i) : (network G a b S u v i).1 = (H.arc i).1 ∧
      (network G a b S u v i).2.1 = (H.arc i).2.1 ∧
      ((network G a b S u v i).2.2:ℝ) = (b:ℝ) * (H.arc i).2.2 := by
    rcases i with ((e|w)|((e|e)|(w|w))) <;> refine ⟨rfl,rfl,?_⟩
    · exact (mul_one _).symm
    · exact eq.symm
    · exact he.symm
    · exact he.symm
    · by_cases hw : w ∈ ({u,v} : Finset (Fin n))
      · simp only [network,H,Network.arc,pair,ite_eq_left hw]; exact he.symm
      simp only [network,H,Network.arc,pair,ite_eq_right hw,Nat.cast_zero,mul_zero]
    · by_cases hw : w ∈ Sᶜ
      · simp only [network,H,Network.arc,pair,ite_eq_left hw]; exact he.symm
      simp only [network,H,Network.arc,pair,ite_eq_right hw,Nat.cast_zero,mul_zero]
  change (b:ℝ) * H.cost C = _
  rw [Network.cost,mul_sum,IntegerCut.value,Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  obtain ⟨ha,hb,hc⟩ := arc i
  rw [ha,hb,Nat.cast_ite,hc,Nat.cast_zero,mul_ite,mul_zero]

theorem penalty_bound (ha : a ≤ 2^k) (hb : b ≤ 2^k) (n m : ℕ) :
    penalty n m a b ≤ 2^(k+(m+n+1)) := by
  rw [pow_add]
  refine le_trans ?_ (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le)
  rw [mul_add,mul_add,mul_one]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ hb) (Nat.mul_le_mul_right _ ha)) hb

theorem capacity_bound (ha : a ≤ 2^k) (hb : b ≤ 2^k) (S : Finset (Fin n))
    (u v : Fin n) (i : Arc n m) : (network G a b S u v i).2.2 ≤ 2^(k+(m+n+1)) := by
  have lo := Nat.pow_le_pow_right (n := 2) (by decide : 0 < 2) (Nat.le_add_right k (m+n+1))
  have h := penalty_bound ha hb n m
  rcases i with ((e|w)|((e|e)|(w|w)))
  · exact hb.trans lo
  · exact ha.trans lo
  · exact h
  · exact h
  · simp only [network]; split <;> omega
  · simp only [network]; split <;> omega

variable (D : IntegerCut.Solver)

theorem minimum (hb : 0 < b) (eq : (b:ℝ)*q = a) (S : Finset (Fin n)) (u v : Fin n) :
    (pair G q S u v).Minimum (D.solve (network G a b S u v)) := by
  intro C
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < b by positivity)
  rw [network_cost eq,network_cost eq]
  exact_mod_cast D.minimum _ _

abbrev Entry (n m : ℕ) := (Fin n × Fin n) × Cut n m

def answers (G : Graph n m) (a b : ℕ) (S : Finset (Fin n)) : List (Entry n m) :=
  (List.finRange n ×ˢ List.finRange n).map fun p =>
    (p, D.solve (network G a b S p.1 p.2))

def accept (G : Graph n m) (a b : ℕ) (S : Finset (Fin n)) (e : Entry n m) :=
  decide (e.1.1 ∈ S ∧ e.1.2 ∈ S ∧ e.1.1 ≠ e.1.2 ∧
    a * e.2.1.card ≤ b * (G.inside e.2.1).card + a)

theorem answers_length (G : Graph n m) (a b : ℕ) (S : Finset (Fin n)) :
    (answers D G a b S).length = n*n := by simp [answers,List.length_product]

theorem score (hb : 0 < b) (eq : (b:ℝ)*q = a) (S : Finset (Fin n)) (u v : Fin n)
    (Y : Finset (Fin n)) :
    a*Y.card ≤ b*(G.inside Y).card+a ↔ -q ≤ (pair G q S u v).objective Y := by
  rw [pair_score,← mul_le_mul_iff_right₀ (show (0:ℝ) < b by positivity),
    ← mul_assoc,eq,mul_sub,mul_one,sub_le_iff_le_add]
  norm_cast

theorem found (hb : 0 < b) (eq : (b:ℝ)*q = a) (S : Finset (Fin n)) :
    (answers D G a b S).any (accept G a b S) = true ↔ ∃ Y ⊆ S, Dense G q Y := by
  have hq : 0 ≤ q :=
    nonneg_of_mul_nonneg_right (by rw [eq]; positivity : 0 ≤ (b:ℝ)*q) (by positivity)
  have good (u v : Fin n) (hu : u ∈ S) (hv : v ∈ S) :=
    (pair G q S u v).optimum (fun _ => by simp [pair]) hq (by simp [pair,hu,hv])
      (minimum D hb eq S u v)
  simp only [answers,List.any_map,List.any_eq_true,
    Function.comp_apply,accept,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨u,v⟩,_,hu,hv,huv,hd⟩
    let Y := (D.solve (network G a b S u v)).1
    obtain ⟨hu',hv',hsub⟩ := (pair_allowed G q S u v Y).mp (good u v hu hv).1
    exact ⟨Y,hsub,one_lt_card.mpr ⟨u,hu',v,hv',huv⟩,
      (pair_score G q S u v Y).mp ((score hb eq S u v Y).mp hd)⟩
  rintro ⟨Y,hY,h2,h⟩
  obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp h2
  exact ⟨(u,v),by simp [List.mem_product],hY hu,hY hv,huv,(score hb eq S u v _).mpr
    (((pair_score G q S u v Y).mpr h).trans
      ((good u v (hY hu) (hY hv)).2 Y ((pair_allowed _ _ _ _ _ _).mpr ⟨hu,hv,hY⟩)))⟩

end ThinTrees.Site.DenseSearch
