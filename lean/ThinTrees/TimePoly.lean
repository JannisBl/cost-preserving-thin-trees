module

public import Mathlib

@[expose] public section

/-! # Uniform polynomial bounds in the binary cost model

The variable is the input length, augmented by the reciprocal accuracy
where the statement permits this. Coefficients and exponents are fixed
before any input is chosen. -/

namespace ThinTrees.Time

inductive Poly : (ℕ → ℕ) → Prop where
  | id : Poly (fun n => n)
  | const (c : ℕ) : Poly (fun _ => c)
  | add {f g} : Poly f → Poly g → Poly (fun n => f n + g n)
  | mul {f g} : Poly f → Poly g → Poly (fun n => f n * g n)

namespace Poly
variable {f g : ℕ → ℕ}

theorem pow (hf : Poly f) (d : ℕ) : Poly (fun n => f n ^ d) := by
  induction d with
  | zero => simpa using const 1
  | succ d ih => simp only [pow_succ]; exact ih.mul hf

theorem comp (hf : Poly f) (hg : Poly g) : Poly (fun n => f (g n)) := by
  induction hf with
  | id => exact hg
  | const c => exact const c
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b

theorem mono (hf : Poly f) : Monotone f := by
  induction hf with
  | id => exact monotone_id
  | const c => exact monotone_const
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact fun _ _ h => Nat.mul_le_mul (a h) (b h)

theorem power_bound (hf : Poly f) : ∃ d : ℕ, ∀ n : ℕ, f n ≤ (n+2)^d := by
  induction hf with
  | id => exact ⟨1,by simp⟩
  | const c =>
    exact ⟨c,fun n => (Nat.lt_two_pow_self (n := c)).le.trans (Nat.pow_le_pow_left (by omega) _)⟩
  | @mul f g _ _ a b =>
    obtain ⟨u,hu⟩ := a
    obtain ⟨v,hv⟩ := b
    exact ⟨u+v,fun n => by rw [pow_add]; exact Nat.mul_le_mul (hu n) (hv n)⟩
  | @add f g _ _ a b =>
    obtain ⟨u,hu⟩ := a
    obtain ⟨v,hv⟩ := b
    refine ⟨max u v + 1,fun n => ?_⟩
    rw [pow_succ]
    have h₁ := (hu n).trans (Nat.pow_le_pow_right (by omega) (le_max_left u v))
    have h₂ := (hv n).trans (Nat.pow_le_pow_right (by omega) (le_max_right u v))
    rw [mul_add, mul_two]
    dsimp only
    omega

end Poly

end ThinTrees.Time
