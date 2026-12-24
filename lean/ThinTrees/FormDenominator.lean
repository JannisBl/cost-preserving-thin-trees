module

public import ThinTrees.RationalForm

@[expose] public section
/-! # A common denominator independent of the test matrix

The only nonintegral coefficients of the response are κ / ⌈√k⌉. There are
at most two marks for each retained record. Thus (2|E|)! clears every
coefficient in every round for a fixed decomposition.
-/

noncomputable section
namespace ThinTrees.Form

def Clears (d : ℕ) (x : ℝ) := ∃ z : ℤ, (d:ℝ) * x = z

def denominator (m : ℕ) := (2*m).factorial

theorem denominator_pos (m : ℕ) : 0 < denominator m := Nat.factorial_pos _

theorem denominator_bound (m : ℕ) : denominator m ≤ 2 ^ ((2*m)^2) := by
  have h : 2*m ≤ 2^(2*m) := (Nat.lt_two_pow_self).le
  rw [denominator, sq (2*m), pow_mul]
  exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left h _)

variable {x y : ℝ} {d e : ℕ} {ι α : Type*}

namespace Clears

theorem nat (d n : ℕ) : Clears d n := ⟨(d:ℤ)*n, by simp⟩
theorem zero (d : ℕ) : Clears d 0 := ⟨0, by simp⟩
theorem one (d : ℕ) : Clears d 1 := ⟨d, by simp⟩

theorem rational (a : Clears d x) (hd : 0 < d) : RationalValue x := by
  obtain ⟨z,hz⟩ := a
  refine ⟨z/d,?_⟩
  push_cast
  exact (eq_div_iff (by positivity : (d:ℝ) ≠ 0)).mpr ((mul_comm _ _).trans hz)

theorem add (a : Clears d x) (b : Clears d y) : Clears d (x+y) := by
  obtain ⟨s,hs⟩ := a
  obtain ⟨t,ht⟩ := b
  exact ⟨s+t,by rw [mul_add,hs,ht,Int.cast_add]⟩

theorem sub (a : Clears d x) (b : Clears d y) : Clears d (x-y) := by
  obtain ⟨s,hs⟩ := a
  obtain ⟨t,ht⟩ := b
  exact ⟨s-t,by rw [mul_sub,hs,ht,Int.cast_sub]⟩

theorem mul (a : Clears d x) (b : Clears e y) : Clears (d*e) (x*y) := by
  obtain ⟨s,hs⟩ := a
  obtain ⟨t,ht⟩ := b
  exact ⟨s*t,by rw [Nat.cast_mul,mul_mul_mul_comm,hs,ht,Int.cast_mul]⟩

theorem mul_int (a : Clears d x) (b : Clears 1 y) : Clears d (x*y) := by
  simpa using a.mul b

theorem sum {s : Finset α} {f : α → ℝ} (a : ∀ i ∈ s, Clears d (f i)) :
    Clears d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero d
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (a i (by simp)).add (ih fun j hj => a j (Finset.mem_insert_of_mem hj))

theorem matching {k m : ℕ} (hk : k ≤ 2*m) (u : ℕ) :
    Clears (denominator m) ((u:ℝ) / ⌈Real.sqrt k⌉₊) := by
  let v := ⌈Real.sqrt k⌉₊
  rcases Nat.eq_zero_or_pos v with he|he
  · change Clears _ (_ / (v:ℝ))
    rw [he,Nat.cast_zero,div_zero]
    exact zero _
  have hv : v ≤ k := by
    apply Nat.ceil_le.mpr
    apply (Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _,?_⟩)
    exact_mod_cast Nat.le_self_pow (by decide) k
  obtain ⟨a,ha⟩ := Nat.dvd_factorial he (hv.trans hk)
  refine ⟨(a:ℤ)*u,?_⟩
  change ((2*m).factorial:ℝ) * ((u:ℝ)/v) = _
  rw [ha]
  push_cast
  have : (v:ℝ) ≠ 0 := by positivity
  field_simp

end Clears

def OnGrid (d : ℕ) (A : Matrix ι ι ℝ) := ∀ i j, Clears d (A i j)

namespace OnGrid

variable {A B : Matrix ι ι ℝ}

theorem zero (d : ℕ) : OnGrid d (0 : Matrix ι ι ℝ) := fun _ _ => Clears.zero _

theorem rational (a : OnGrid d A) (hd : 0 < d) : IsRationalMatrix A :=
  fun i j => (a i j).rational hd

theorem add (a : OnGrid d A) (b : OnGrid d B) : OnGrid d (A+B) :=
  fun i j => (a i j).add (b i j)

theorem sub (a : OnGrid d A) (b : OnGrid d B) : OnGrid d (A-B) :=
  fun i j => (a i j).sub (b i j)

theorem smul (a : OnGrid 1 A) (b : Clears d x) : OnGrid d (x • A) :=
  fun i j => b.mul_int (a i j)

theorem sum {s : Finset α} {f : α → Matrix ι ι ℝ}
    (a : ∀ i ∈ s, OnGrid d (f i)) : OnGrid d (∑ i ∈ s, f i) := by
  intro i j
  rw [Matrix.sum_apply]
  exact Clears.sum fun k hk => a k hk i j

end OnGrid
end ThinTrees.Form
