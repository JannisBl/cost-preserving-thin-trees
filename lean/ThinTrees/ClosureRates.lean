module

public import ThinTrees.ClosureCapacity
public import ThinTrees.Reserve

@[expose] public section

/-! # Rational strength guarantees and their binary size, Section 2.3

The initial rate is t. On an inner descent the denominator need only
be multiplied by ⌈s^(1/4)⌉. The analytic lower bound `reserve` controls
the losses and does not enter the rational capacity calculation.
-/

noncomputable section
namespace ThinTrees.Site

/-- A rational strength guarantee for a quotient of rank r. -/
structure Rate (n t r : ℕ) (q : ℝ) : Prop where
  size : r ≤ n
  lower : reserve t r ≤ q
  upper : q ≤ t
  digits : ∃ a b : ℕ, 0 < b ∧ b ≤ (n+1)^(n-r) ∧ (b:ℝ)*q = a

namespace Rate

variable {n t r u s : ℕ} {q : ℝ}

theorem initial (hr : r ≤ n) : Rate n t r t :=
  ⟨hr,reserve_upper _ _,le_rfl,t,1,by decide,Nat.one_le_pow _ _ (by omega),by simp⟩

theorem nonnegative (h : Rate n t r q) : 0 ≤ q := by
  obtain ⟨a,b,hb,_,he⟩ := h.digits
  exact nonneg_of_mul_nonneg_right (by rw [he]; positivity : 0 ≤ (b:ℝ)*q) (by positivity)

theorem encoded (h : Rate n t r q) : Closure.Encoded (t+(n+1)*n) q := by
  obtain ⟨a,b,hb,hb',he⟩ := h.digits
  have hs : a ≤ t*b := by
    have : (a:ℝ) ≤ (t:ℝ) * b := by rw [← he,mul_comm (t:ℝ)]; gcongr; exact h.upper
    exact_mod_cast this
  have hh : b ≤ 2^((n+1)*n) := by
    refine hb'.trans ((Nat.pow_le_pow_right (by omega) (Nat.sub_le n r)).trans ?_)
    rw [pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  have ht : t*b ≤ 2^(t+(n+1)*n) := by
    rw [pow_add]
    exact Nat.mul_le_mul Nat.lt_two_pow_self.le hh
  exact ⟨a,b,hb,hs.trans ht,hh.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)),he⟩

theorem outer (h : Rate n t r q) (hu : 0 < u) (hur : u ≤ r) : Rate n t u q := by
  obtain ⟨a,b,hb,hb',he⟩ := h.digits
  exact ⟨hur.trans h.size,(reserve_outer hu hur).trans h.lower,h.upper,
    a,b,hb,hb'.trans (Nat.pow_le_pow_right (by omega) (by omega)),he⟩

theorem inner (h : Rate n t r q) (hu : 0 < u) (hs : 0 < s) (hs' : s ≤ r+1)
    (ha : u ≤ 2*s) (he : 10*u ≤ 7*r) (ht : 200 * (tau t : ℝ) ≤ t) :
    Rate n t u (q - splitLoss (tau t) s) := by
  have hr := h.size
  have hlo : reserve t u ≤ q - splitLoss (tau t) s :=
    (reserve_inner hu hs ha he).trans (sub_le_sub h.lower le_rfl)
  have h0 : 0 ≤ q - splitLoss (tau t) s := by
    linarith [reserve_lower (t := t) hu,Nat.cast_nonneg (α:=ℝ) (tau t)]
  refine ⟨by omega,hlo,(sub_le_self _ (by unfold splitLoss; positivity)).trans h.upper,?_⟩
  obtain ⟨a,b,hb,hb',heq⟩ := h.digits
  let d := ⌈(s:ℝ)^(1/4:ℝ)⌉₊
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ s := Nat.ceil_le.mpr (Real.rpow_le_self_of_one_le
    (by exact_mod_cast hs) (by norm_num))
  have hb'' : b*d ≤ (n+1)^(n-u) := by
    refine (Nat.mul_le_mul hb' (show d ≤ n+1 by omega)).trans ?_
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hz : ((b*d:ℕ):ℝ) * (q - splitLoss (tau t) s) =
      ((a*d:ℕ):ℝ) - ((2*tau t*b:ℕ):ℝ) := by
    change _ * (q - 2 * (tau t:ℝ) / d) = _
    push_cast
    rw [← heq]
    field_simp
  have hsub : 2 * tau t * b ≤ a*d := by
    have hnn := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (b*d)) h0
    rw [hz,sub_nonneg] at hnn
    exact_mod_cast hnn
  exact ⟨a*d - 2*tau t*b,b*d,Nat.mul_pos hb hd,hb'',hz.trans (Nat.cast_sub hsub).symm⟩

end Rate
end ThinTrees.Site
