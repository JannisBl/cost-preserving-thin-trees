module

public import ThinTrees.Perturb

@[expose] public section
/-! # Exact rational arithmetic in the matrix responses -/

noncomputable section
namespace ThinTrees
open Matrix

variable {ι : Type*}

def RationalValue (x : ℝ) : Prop := ∃ q : ℚ, x = (q:ℝ)

namespace RationalValue
variable {x y : ℝ}

theorem zero : RationalValue 0 := ⟨0,by simp⟩
theorem one : RationalValue 1 := ⟨1,by simp⟩
theorem nat (n : ℕ) : RationalValue n := ⟨n,by simp⟩
theorem add (a : RationalValue x) (b : RationalValue y) : RationalValue (x+y) := by
  obtain ⟨s,rfl⟩ := a
  obtain ⟨t,rfl⟩ := b
  exact ⟨s+t,by simp⟩
theorem sub (a : RationalValue x) (b : RationalValue y) : RationalValue (x-y) := by
  obtain ⟨s,rfl⟩ := a
  obtain ⟨t,rfl⟩ := b
  exact ⟨s-t,by simp⟩
theorem mul (a : RationalValue x) (b : RationalValue y) : RationalValue (x*y) := by
  obtain ⟨s,rfl⟩ := a
  obtain ⟨t,rfl⟩ := b
  exact ⟨s*t,by simp⟩
theorem inv (a : RationalValue x) : RationalValue x⁻¹ := by
  obtain ⟨s,rfl⟩ := a
  exact ⟨s⁻¹,by simp⟩
theorem div (a : RationalValue x) (b : RationalValue y) : RationalValue (x/y) := by
  rw [div_eq_mul_inv]
  exact a.mul b.inv
theorem sum {s : Finset ι} {f : ι → ℝ} (a : ∀ i ∈ s, RationalValue (f i)) :
    RationalValue (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (a i (by simp)).add (ih fun j hj => a j (Finset.mem_insert_of_mem hj))

end RationalValue

def IsRationalMatrix (L : Matrix ι ι ℝ) : Prop := ∀ i j, RationalValue (L i j)

namespace IsRationalMatrix
variable {A B : Matrix ι ι ℝ} {x : ℝ}

theorem zero : IsRationalMatrix (0 : Matrix ι ι ℝ) := fun _ _ => RationalValue.zero

theorem one [DecidableEq ι] : IsRationalMatrix (1 : Matrix ι ι ℝ) := by
  intro i j
  rw [Matrix.one_apply]
  split
  · exact RationalValue.one
  · exact RationalValue.zero

theorem add (a : IsRationalMatrix A) (b : IsRationalMatrix B) : IsRationalMatrix (A+B) :=
  fun i j => (a i j).add (b i j)

theorem sub (a : IsRationalMatrix A) (b : IsRationalMatrix B) : IsRationalMatrix (A-B) :=
  fun i j => (a i j).sub (b i j)

theorem smul (a : IsRationalMatrix A) (b : RationalValue x) : IsRationalMatrix (x • A) :=
  fun i j => b.mul (a i j)

theorem sum {α : Type*} {s : Finset α} {f : α → Matrix ι ι ℝ}
    (a : ∀ i ∈ s, IsRationalMatrix (f i)) : IsRationalMatrix (∑ i ∈ s, f i) := by
  intro i j
  rw [Matrix.sum_apply]
  exact RationalValue.sum fun k hk => a k hk i j

theorem mul [Fintype ι] (a : IsRationalMatrix A) (b : IsRationalMatrix B) :
    IsRationalMatrix (A*B) := by
  intro i j
  rw [Matrix.mul_apply]
  exact RationalValue.sum fun k _ => (a i k).mul (b k j)

theorem pow [Fintype ι] [DecidableEq ι] (a : IsRationalMatrix A) (k : ℕ) :
    IsRationalMatrix (A^k) := by
  induction k with
  | zero => rw [pow_zero]; exact one
  | succ k ih => rw [pow_succ]; exact ih.mul a

theorem trace [Fintype ι] (a : IsRationalMatrix A) : RationalValue A.trace :=
  RationalValue.sum fun i _ => a i i

end IsRationalMatrix
end ThinTrees
