module

public import Mathlib

@[expose] public section

/-! # A rational arithmetic cost model for Lemma 3.6

A budget of b bounds the absolute numerator and positive denominator by
2^b. A derivation records exactly which operands may be read. We charge
the operand size at each read, and one unit per arithmetic operation.
This single budget bounds both the operation count and every intermediate
operand size, even when an expression is evaluated without sharing.
-/

namespace ThinTrees.Optimization
open Finset

def Bits (b : ℕ) (x : ℚ) : Prop := x.num.natAbs ≤ 2^b ∧ x.den ≤ 2^b

namespace Bits
variable {b c : ℕ} {x y : ℚ}

theorem mono (h : Bits b x) (hbc : b ≤ c) : Bits c x :=
  have hh : 2^b ≤ (2:ℕ)^c := Nat.pow_le_pow_right (by decide) hbc
  ⟨h.1.trans hh,h.2.trans hh⟩

theorem of_fraction {p q : ℤ} (hq : q ≠ 0)
    (hp : p.natAbs ≤ 2^b) (hd : q.natAbs ≤ 2^b) (he : x = (p:ℚ)/q) : Bits b x := by
  obtain ⟨a,ha,hb⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den p hq
  rw [← he] at ha hb
  have hn : 1 ≤ a.natAbs := Int.natAbs_pos.mpr (fun hz => hq (by rw [hb,hz,zero_mul]))
  rw [ha,Int.natAbs_mul] at hp
  rw [hb,Int.natAbs_mul,Int.natAbs_natCast] at hd
  exact ⟨(Nat.le_mul_of_pos_left _ hn).trans hp,(Nat.le_mul_of_pos_left _ hn).trans hd⟩

theorem abs_le (h : Bits b x) : |x| ≤ (2:ℚ)^b := by
  have ha : |(x.num:ℚ)| ≤ (2:ℚ)^b := by
    rw [← Int.cast_abs,← Int.natCast_natAbs]
    exact_mod_cast h.1
  have hd : (1:ℚ) ≤ x.den := by exact_mod_cast x.den_pos
  rw [← Rat.mul_den_eq_num,abs_mul,abs_of_pos (by linarith : 0 < (x.den:ℚ))] at ha
  exact (le_mul_of_one_le_right (abs_nonneg x) hd).trans ha

theorem mul (hx : Bits b x) (hy : Bits c y) : Bits (b+c) (x*y) := by
  refine of_fraction (p := x.num*y.num) (q := (x.den : ℤ)*y.den) ?_ ?_ ?_ ?_
  · exact mul_ne_zero (by exact_mod_cast x.den_ne_zero) (by exact_mod_cast y.den_ne_zero)
  · rw [Int.natAbs_mul,pow_add]; exact Nat.mul_le_mul hx.1 hy.1
  · rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,pow_add]; exact Nat.mul_le_mul hx.2 hy.2
  · push_cast
    rw [← div_mul_div_comm, Rat.num_div_den, Rat.num_div_den]

theorem neg (hx : Bits b x) : Bits b (-x) := by simpa [Bits] using hx

theorem inv (hx : Bits b x) : Bits b x⁻¹ := by
  constructor
  · rw [Rat.num_inv, Int.natAbs_mul,Int.natAbs_natCast]
    have hs : x.num.sign.natAbs ≤ 1 := by
      cases h : x.num with
      | ofNat n => cases n <;> simp [Int.sign]
      | negSucc n => simp [Int.sign]
    exact (Nat.mul_le_mul_right x.den hs).trans (by simpa using hx.2)
  · rw [Rat.den_inv]
    split
    · exact Nat.one_le_two_pow
    exact hx.1

theorem div (hx : Bits b x) (hy : Bits c y) : Bits (b+c) (x/y) := by
  rw [div_eq_mul_inv]; exact hx.mul hy.inv

theorem add (hx : Bits b x) (hy : Bits c y) : Bits (b+c+1) (x+y) := by
  refine of_fraction (p := x.num*y.den + y.num*x.den) (q := (x.den : ℤ)*y.den) ?_ ?_ ?_ ?_
  · exact mul_ne_zero (by exact_mod_cast x.den_ne_zero) (by exact_mod_cast y.den_ne_zero)
  · apply (Int.natAbs_add_le _ _).trans
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,pow_succ,pow_add]
    rw [mul_two]
    exact Nat.add_le_add (Nat.mul_le_mul hx.1 hy.2) ((Nat.mul_le_mul hy.1 hx.2).trans (mul_comm _ _).le)
  · rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,pow_succ,pow_add]
    exact (Nat.mul_le_mul hx.2 hy.2).trans (Nat.le_mul_of_pos_right _ (by decide))
  · push_cast
    rw [← Rat.mul_den_eq_num, ← Rat.mul_den_eq_num y]
    have hxp := x.den_pos
    have hyp := y.den_pos
    field_simp

theorem sub (hx : Bits b x) (hy : Bits c y) : Bits (b+c+1) (x-y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem integer {p : ℤ} (hp : p.natAbs ≤ 2^b) : Bits b (p:ℚ) := by
  simpa [Bits, Nat.one_le_two_pow] using hp

theorem natural (n : ℕ) : Bits n (n:ℚ) := by
  simpa using integer (p := n) (b := n) (by simpa using (Nat.lt_two_pow_self (n := n)).le)

theorem round_le (hx : Bits b x) : (round x).natAbs ≤ 2^(b+1) := by
  have hr : |(round x : ℚ)| ≤ 2^(b+1) := by
    have hh := abs_sub_round x
    rw [pow_succ]
    have ht : (1:ℚ) ≤ 2^b := one_le_pow₀ (by norm_num)
    linarith [abs_sub_abs_le_abs_sub (round x : ℚ) x, abs_sub_comm (round x : ℚ) x, hx.abs_le]
  rw [← Int.cast_abs,← Int.natCast_natAbs] at hr
  exact_mod_cast hr

end Bits

/-- `Work I n x` certifies an arithmetic evaluation of x from the allowed
operands I. Small integral literals are charged their absolute values. -/
inductive Work (I : ℚ → Prop) : ℕ → ℚ → Prop where
  | read {x b} : I x → Bits b x → Work I (b+1) x
  | lit (p : ℤ) : Work I (p.natAbs + 1) (p:ℚ)
  | add {x y a b} : Work I a x → Work I b y → Work I (a+b+1) (x+y)
  | sub {x y a b} : Work I a x → Work I b y → Work I (a+b+1) (x-y)
  | mul {x y a b} : Work I a x → Work I b y → Work I (a+b+1) (x*y)
  | div {x y a b} : Work I a x → Work I b y → Work I (a+b+1) (x/y)
  | mono {x a b} : Work I a x → a ≤ b → Work I b x

namespace Work
variable {I : ℚ → Prop} {a : ℕ} {x : ℚ}

theorem bits (h : Work I a x) : Bits a x := by
  induction h with
  | read _ h => exact h.mono (by omega)
  | lit p => exact Bits.integer (Nat.lt_two_pow_self.le.trans (by gcongr; omega))
  | add _ _ ha hb => exact ha.add hb
  | sub _ _ ha hb => exact ha.sub hb
  | mul _ _ ha hb => exact (ha.mul hb).mono (by omega)
  | div _ _ ha hb => exact (ha.div hb).mono (by omega)
  | mono _ h ha => exact ha.mono h

theorem nat (n : ℕ) : Work I (n+1) (n:ℚ) := by simpa using lit (I := I) (n:ℤ)
theorem one : Work I 2 1 := by simpa using nat (I := I) 1
theorem two : Work I 3 2 := by simpa using nat (I := I) 2

theorem pow (h : Work I a x) (n : ℕ) : Work I (2+n*(a+1)) (x^n) := by
  induction n with
  | zero => simpa using (one (I := I))
  | succ n ih =>
    rw [pow_succ]
    exact (ih.mul h).mono (by rw [Nat.succ_mul]; omega)

theorem sum {α : Type*} (s : Finset α) (f : α → ℚ) (h : ∀ i ∈ s, Work I a (f i)) :
    Work I (1+s.card*(a+1)) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (nat (I := I) 0)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.succ_mul]
    exact ((h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))).mono (by omega)

end Work
end ThinTrees.Optimization
