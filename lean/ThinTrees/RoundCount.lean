module

public import ThinTrees.Restarts
public import ThinTrees.FormTaylorBits

@[expose] public section

/-! # Uniform round and Taylor degree bounds including adaptive restarts -/

noncomputable section
namespace ThinTrees.Refined
open Form

variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}

def inverseRate (n t : ℕ) := 10 * (n+1)^2 * (100*(1+(n+1)+t*n))^12
def roundLimit (n t : ℕ) := 16 * (n * (t*n+1)) * (inverseRate n t)^2

theorem inverseRate_eq (T : Pack G x t) :
    margin n / budget T = (inverseRate n t : ℝ)⁻¹ := by
  simp only [inverseRate,margin,budget,size_trees]
  push_cast
  rw [one_div,div_eq_mul_inv]
  simp only [mul_inv]

theorem rounds_le (P : Pool T) : rounds P ≤ roundLimit n t := by
  have he : (Fintype.card P.Edge:ℝ) ≤ Form.size T := by
    simpa [Form.size] using P.subset (fun _ => 1) (fun _ => by norm_num)
  rw [size_trees] at he
  apply Nat.ceil_le.mpr
  rw [inverseRate_eq,inv_pow,div_inv_eq_mul,roundLimit,Fintype.card_prod,Fintype.card_option,
    Fintype.card_fin]
  push_cast
  gcongr

/-- Every attempt (including the successful one) has the same upper
bound in terms of the original packing, regardless of all earlier splits. -/
theorem Run.budget {A B : Refined T} {k : ℕ} {C : ℝ} (run : Run C A B k) :
    (∀ D : Refined T, rounds D.pool ≤ roundLimit n t) ∧
      (k+1) * roundLimit n t ≤ (n+1) * roundLimit n t :=
  ⟨fun D => rounds_le D.pool,Nat.mul_le_mul_right _
    (Nat.succ_le_succ (run.result.2.2.trans (Nat.sub_le _ _)))⟩

theorem degree_le (P : Pool T) {a : ℕ}
    (hmin : ∀ j, Taylor.Sufficient (margin n/budget T/4 * rounds P) (margin n/budget T) j →
      a ≤ j) :
    a ≤ max 1 (max (3*roundLimit n t) (Nat.clog 2 (32*inverseRate n t))) := by
  have hr : 0 < margin n / budget T := div_pos (by unfold margin; positivity) (budget_pos _)
  obtain ⟨j,hj,_,hu⟩ := Taylor.term_bound (margin n/budget T/4 * rounds P) hr
  refine (hmin _ hj).trans (hu.trans ?_)
  rw [inverseRate_eq,div_inv_eq_mul]
  have he : ⌈32*(inverseRate n t:ℝ)⌉₊ = 32 * inverseRate n t := by
    exact_mod_cast Nat.ceil_natCast (R := ℝ) (32 * inverseRate n t)
  rw [he]
  apply max_le_max le_rfl
  apply max_le_max _ le_rfl
  apply Nat.ceil_le.mpr
  have hi : (1:ℝ) ≤ inverseRate n t := by
    exact_mod_cast (show 0 < inverseRate n t from by unfold inverseRate; positivity)
  have hs := inv_le_one_of_one_le₀ hi
  have hl : (rounds P : ℝ) ≤ roundLimit n t := by exact_mod_cast rounds_le P
  push_cast
  nlinarith only [hl,mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) (rounds P))]

end ThinTrees.Refined
