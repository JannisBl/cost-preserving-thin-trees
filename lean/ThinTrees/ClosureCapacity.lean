module

public import ThinTrees.ClosureNetwork

@[expose] public section

/-! # Binary size of the maximum-closure network

A common denominator scales capacities only. No edge copies are
generated in the closure calculation. If each input numerator and
denominator is at most 2^k, each scaled arc value is at most
(m+n+1) · 2^(k(m+2)).
-/

noncomputable section
namespace ThinTrees.Closure
open Finset

variable {n m k : ℕ}

def Encoded (k : ℕ) (z : ℝ) : Prop :=
  ∃ u v : ℕ, 0 < v ∧ u ≤ 2^k ∧ v ≤ 2^k ∧ (v:ℝ) * z = u

private lemma simultaneous {x : EdgeVec m} {y : ℝ}
    (hx : ∀ e, Encoded k (x e)) (hy : Encoded k y) :
    ∃ B : ℕ, 0 < B ∧ B ≤ 2^(k*(m+1)) ∧
      (∀ e, ∃ u : ℕ, u ≤ 2^(k*(m+2)) ∧ (B:ℝ) * x e = u) ∧
      (∃ v : ℕ, v ≤ 2^(k*(m+2)) ∧ (B:ℝ) * y = v) := by
  unfold Encoded at hx hy
  choose a d hd ha hd' he using hx
  obtain ⟨b,c,hc,hb,hc',hy⟩ := hy
  let B := c * ∏ e, d e
  have hB : 0 < B := Nat.mul_pos hc (prod_pos fun e _ ↦ hd e)
  have hB' : B ≤ 2^(k*(m+1)) := by
    have hprod : ∏ e, d e ≤ ∏ _e : Fin m, 2^k :=
      prod_le_prod fun e _ ↦ hd' e
    refine (Nat.mul_le_mul hc' hprod).trans ?_
    rw [prod_const,card_univ,Fintype.card_fin, pow_mul, pow_succ,mul_comm]
  have aux (p q : ℕ) (z : ℝ) (hp : p ≤ 2^k) (hq : q ∣ B) (hz : (q:ℝ) * z = p) :
      ∃ u : ℕ, u ≤ 2^(k*(m+2)) ∧ (B:ℝ)*z = u := by
    refine ⟨(B/q)*p,?_,?_⟩
    · refine (Nat.mul_le_mul ((Nat.div_le_self B q).trans hB') hp).trans ?_
      rw [← pow_add, show k*(m+1)+k = k*(m+2) by ring]
    have hh : ((B/q:ℕ):ℝ)*q = B := by exact_mod_cast Nat.div_mul_cancel hq
    conv_rhs => rw [Nat.cast_mul,← hz,← mul_assoc,hh]
  refine ⟨B,hB,hB',fun i ↦ aux _ _ _ (ha i) ?_ (he i),aux _ _ _ hb (dvd_mul_right _ _) hy⟩
  exact dvd_mul_of_dvd_right (dvd_prod_of_mem d (mem_univ i)) _

namespace Network

theorem capacity_bound (N : Network n m) (hx : ∀ e, Encoded k (N.x e)) (hf : Encoded k N.fee) :
    ∃ B : ℕ, 0 < B ∧ B ≤ 2^(k*(m+1)) ∧
      ∀ i : Arc n m, ∃ z : ℕ, z ≤ (m+n+1) * 2^(k*(m+2)) ∧
        (B:ℝ) * (N.arc i).2.2 = z := by
  obtain ⟨B,hB,hB',hu,v,hv,hv'⟩ := simultaneous hx hf
  choose u hu hu' using hu
  let M := 2^(k*(m+2))
  let D := (∑ e, u e) + v*n + B
  have he : (B:ℝ) * N.big = D := by
    unfold big D
    rw [mul_add,mul_add,mul_sum,← mul_assoc,hv']
    simp [hu']
  have hD : D ≤ (m+n+1)*M := by
    have h1 : ∑ e, u e ≤ m*M := by
      simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using
        (sum_le_sum (s := univ) fun i _ ↦ hu i)
    have h2 : v*n ≤ n*M := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hv
    have h3 : B ≤ M := hB'.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left k (by omega)))
    unfold D
    rw [add_mul,add_mul,one_mul]
    exact Nat.add_le_add (Nat.add_le_add h1 h2) h3
  have hM : M ≤ (m+n+1)*M := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨B,hB,hB',?_⟩
  rintro ((e|i)|((e|e)|(i|i)))
  · exact ⟨_,(hu _).trans hM,hu' e⟩
  · exact ⟨_,hv.trans hM,hv'⟩
  · exact ⟨_,hD,he⟩
  · exact ⟨_,hD,he⟩
  · simp only [arc]; split
    · exact ⟨_,hD,he⟩
    exact ⟨0,by omega,by simp⟩
  simp only [arc]; split
  · exact ⟨_,hD,he⟩
  exact ⟨0,by omega,by simp⟩

end Network
end ThinTrees.Closure
