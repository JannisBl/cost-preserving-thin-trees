module

public import ThinTrees.ClosureRates
public import ThinTrees.IntegerPowers

@[expose] public section

/-! # Propagating the integer numerator and denominator of the rate

The algorithm never uses the analytic reserve to calculate its
capacities. Each inner descent multiplies the denominator by an
integer fourth root rounded upwards. An outer descent changes neither
integer. We bound both integers and intermediate products.
-/

namespace ThinTrees.Site.DenseSearch

structure Price where
  num : ℕ
  den : ℕ

def initial (t : ℕ) : Price := ⟨t,1⟩

def descend (p : Price) (t s : ℕ) : Price :=
  let d := up s 1 4
  ⟨p.num*d-2*up t 7 8*p.den,p.den*d⟩

structure Tracks (p : Price) (n t r : ℕ) (q : ℝ) : Prop where
  rate : Rate n t r q
  pos : 0 < p.den
  bound : p.den ≤ (n+1)^(n-r)
  eq : (p.den:ℝ)*q = p.num

def digits (n t : ℕ) := t + (n+1)*n

namespace Tracks
variable {p : Price} {n t r u s : ℕ} {q : ℝ}

theorem start (hr : r ≤ n) : Tracks (initial t) n t r t :=
  ⟨Rate.initial hr, Nat.one_pos, Nat.one_le_pow _ _ (by omega), by simp [initial]⟩

theorem outer (h : Tracks p n t r q) (hu : 0 < u) (hur : u ≤ r) : Tracks p n t u q :=
  ⟨h.rate.outer hu hur,h.pos,h.bound.trans (Nat.pow_le_pow_right (by omega) (by omega)),h.eq⟩

theorem inner (h : Tracks p n t r q) (hu : 0 < u) (hs : 0 < s) (hs' : s ≤ r+1)
    (ha : u ≤ 2*s) (he : 10*u ≤ 7*r) (ht : 200 * (tau t : ℝ) ≤ t) :
    Tracks (descend p t s) n t u (q - splitLoss (tau t) s) := by
  have hr := h.rate.size
  have hi := h.rate.inner hu hs hs' ha he ht
  have hd := (power_limit (a := 1) (u := 4) (by decide) (by decide) s).1
  have hd' : up s 1 4 = ⌈(s:ℝ)^(1/4:ℝ)⌉₊ := (power_parameters s).2.1
  have hp : 0 < up s 1 4 := by rw [hd']; positivity
  refine ⟨hi,Nat.mul_pos h.pos hp,?_,?_⟩
  · refine (Nat.mul_le_mul h.bound (show up s 1 4 ≤ n+1 by omega)).trans ?_
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hz : ((p.den*up s 1 4 : ℕ):ℝ) * (q - splitLoss (tau t) s) =
      ((p.num*up s 1 4 : ℕ):ℝ) - ((2*up t 7 8*p.den : ℕ):ℝ) := by
    unfold splitLoss
    rw [← hd',(power_parameters t).2.2.2.1]
    push_cast
    rw [← h.eq]
    field_simp
  have hsub : 2*up t 7 8*p.den ≤ p.num*up s 1 4 := by
    have hnn := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (p.den*up s 1 4)) hi.nonnegative
    rw [hz,sub_nonneg] at hnn
    exact_mod_cast hnn
  exact hz.trans (Nat.cast_sub hsub).symm

theorem size (h : Tracks p n t r q) :
    p.num ≤ 2^digits n t ∧ p.den ≤ 2^digits n t := by
  have hs : p.num ≤ p.den*t := by
    have hh : (p.num:ℝ) ≤ (p.den:ℝ) * t := by rw [← h.eq]; gcongr; exact h.rate.upper
    exact_mod_cast hh
  have hd : p.den ≤ 2^((n+1)*n) := by
    refine h.bound.trans ((Nat.pow_le_pow_right (by omega) (Nat.sub_le n r)).trans ?_)
    rw [pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  refine ⟨hs.trans ?_,hd.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))⟩
  rw [digits,add_comm,pow_add]
  exact Nat.mul_le_mul hd Nat.lt_two_pow_self.le

theorem products (h : Tracks p n t r q) (hs : s ≤ r+1) :
    p.num*up s 1 4 ≤ 2^(digits n t + (n+1)) ∧
    p.den*up s 1 4 ≤ 2^(digits n t + (n+1)) ∧
    2*up t 7 8*p.den ≤ 2^(1+t+digits n t) := by
  have hr := h.rate.size
  have hd : up s 1 4 ≤ 2^(n+1) :=
    (power_limit (a := 1) (u := 4) (by decide) (by decide) s).1.trans
      ((show s ≤ n+1 by omega).trans Nat.lt_two_pow_self.le)
  have ht : up t 7 8 ≤ 2^t :=
    (power_limit (a := 7) (u := 8) (by decide) (by decide) t).1.trans Nat.lt_two_pow_self.le
  rw [pow_add,pow_add _ (1+t),pow_add _ 1 t,pow_one]
  exact ⟨Nat.mul_le_mul h.size.1 hd,Nat.mul_le_mul h.size.2 hd,
    Nat.mul_le_mul (Nat.mul_le_mul_left _ ht) h.size.2⟩

end Tracks

end ThinTrees.Site.DenseSearch
