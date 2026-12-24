module

public import ThinTrees.OAIDenseRAM

@[expose] public section

/-! # From rational RAM certificates to optima on real comparison points

For an LP known feasible and bounded over the reals, rational Farkas
certificates and improving rays are impossible. The remaining branch
returns the primal and dual optima of equal value.
-/

namespace ThinTrees.DenseLP
open Finset Matrix
open OAI.Optimization.LinearProgramming (OptimizationOutput Certificate readVector)
open OAI.Optimization.LinearProgramming.RAM

variable {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℚ} {b : Fin m → ℚ} {c : Fin d → ℚ}

lemma cast_row (x : Fin d → ℚ) (i : Fin m) :
    ((A *ᵥ x) i : ℝ) = ∑ j, (A i j:ℝ)*cast x j := by
  simp [mulVec,dotProduct,cast]

lemma cast_cost (c x : Fin d → ℚ) : ((c ⬝ᵥ x : ℚ):ℝ) = obj c (cast x) := by
  simp [dotProduct,obj,cast]

lemma real_point {x : Fin d → ℚ}
    (h : OAI.Optimization.LinearProgramming.Feasible A b x) : Feasible A b (cast x) :=
  fun i => by rw [← cast_row]; exact Rat.cast_le.mpr (h i)

lemma not_farkas (hf : ∃ x, Feasible A b x) (y : Fin m → ℚ) : ¬ Certificate A b y := by
  obtain ⟨x,hx⟩ := hf
  rintro ⟨hy,hd,hn,_⟩
  have hz (j : Fin d) : ∑ i, (A i j:ℝ) * (y i:ℝ) = 0 := by
    have h := cast_row (A := A.transpose) y j
    rw [hd] at h
    simpa [cast] using h.symm
  have he : (∑ i, (∑ j, (A i j:ℝ)*x j) * (y i:ℝ)) = 0 := by
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_eq_zero fun j _ => ?_
    calc
      _ = (∑ i, (A i j:ℝ) * (y i:ℝ)) * x j := by
        rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [hz,zero_mul]
  have hn' : obj b (cast y) < 0 := by rw [← cast_cost]; exact_mod_cast hn
  apply hn'.not_ge
  rw [← he]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hx i)
    (show (0:ℝ) ≤ y i from by exact_mod_cast (show 0 ≤ y i from hy i))

lemma not_ray (hb : ∃ M, ∀ x, Feasible A b x → obj c x ≤ M)
    {u v : Fin d → ℚ} (hu : OAI.Optimization.LinearProgramming.Feasible A b u)
    (hv : A *ᵥ v ≤ 0) (hc : c ⬝ᵥ v = 1) : False := by
  obtain ⟨M,hm⟩ := hb
  let t := max 0 (M + 1 - obj c (cast u))
  have ht : 0 ≤ t := le_max_left _ _
  let z := fun j => cast u j + t * cast v j
  have hsum (r : Fin d → ℚ) : obj r z = obj r (cast u) + t * obj r (cast v) := by
    simp only [obj,z,mul_add,sum_add_distrib,mul_sum]
    exact congrArg (_ + ·) (sum_congr rfl fun j _ => by ring)
  have hfeas : Feasible A b z := by
    intro i
    change obj (A i) z ≤ _
    rw [hsum]
    have hneg : obj (A i) (cast v) ≤ 0 := by
      unfold obj
      rw [← cast_row]
      exact_mod_cast (show (A *ᵥ v) i ≤ 0 from hv i)
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht hneg)).trans
      (real_point hu i)
  have h := hm z hfeas
  rw [hsum,← cast_cost c v,hc,Rat.cast_one,mul_one] at h
  linarith only [h,show M+1-obj c (cast u) ≤ t from le_max_right _ _]

theorem read_optimum {s : State ℚ} (ho : OptimizationOutput A b c s)
    (hf : ∃ x, Feasible A b x) (hb : ∃ M, ∀ x, Feasible A b x → obj c x ≤ M) :
    let x := readVector s 0 d
    let y := readVector s d m
    s.output = some 1 ∧ Feasible A b (cast x) ∧ (∀ i, 0 ≤ y i) ∧
    (∀ j, ∑ i, y i * A i j = c j) ∧ obj c (cast x) = obj b (cast y) := by
  rcases ho with (⟨_,hbad⟩|⟨ht,hp,hy,hd,hc,he,_⟩|⟨_,hu,hv,h⟩)
  · exact (not_farkas hf _ hbad).elim
  · refine ⟨ht,real_point hp,hy,fun j => ?_,?_⟩
    · simpa only [mulVec,dotProduct,transpose_apply,mul_comm] using congrFun hd j
    rw [← cast_cost,← cast_cost,hc,he]
  exact (not_ray hb hu hv h).elim

end ThinTrees.DenseLP
