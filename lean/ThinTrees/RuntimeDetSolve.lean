module

public import ThinTrees.RuntimeDual
public import ThinTrees.RuntimeGraph
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat.Sum

@[expose] public section

/-! # Solving a nonsingular rational system on binary lists

The two signs of each equation give inequalities for the existing
unrestricted-variable LP machine. Its zero objective is bounded for
every instance. Nonsingularity ensures that the returned primal vector
is the prescribed solution. -/

namespace ThinTrees.RuntimeDet
open DenseLP DenseLP.Binary Matrix
open Turing.MultiTapeTM ComputableInPolyTime

abbrev Mat := List (List ℚ)
abbrev encMat := encList encVec

def program (A : Mat) (b : List ℚ) : Instance :=
  (A ++ A.map negate, b ++ negate b, List.replicate b.length 0)

def linear (P : Machine) (A : Mat) (b : List ℚ) := (solve P (program A b)).1

def unitVec (n j : ℕ) : List ℚ := (List.range n).map fun i => if i == j then 1 else 0

def column (P : Machine) (A : Mat) (j : ℕ) := linear P A (unitVec A.length j)

section Time
variable {X : Type} {enc : X ↪ List Bool} {A : X → Mat} {b : X → List ℚ} {j : X → ℕ}

theorem linear_time (P : Machine) (ha : ComputableInPolyTime A enc encMat)
    (hb : ComputableInPolyTime b enc encVec) :
    ComputableInPolyTime (fun x => linear P (A x) (b x)) enc encVec :=
  ((solve_time P).comp ((listAppend' ha (rat_neg.map.map.comp ha)).prod
    ((listAppend' hb (rat_neg.map.comp hb)).prod (replicate (length_list' hb) (const 0))))).fst'

theorem column_time (P : Machine) (ha : ComputableInPolyTime A enc encMat)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => column P (A x) (j x)) enc encVec :=
  linear_time P ha (listTabulate (g := fun x i => if i == j x then (1 : ℚ) else 0)
    (length_list' ha) ((unary_beq (snd _ _) (hj.comp (fst _ _))).ite (const 1) (const 0)))

end Time

variable {n : ℕ}
abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℚ

def pack (A : Square n) : Mat := List.ofFn fun i => List.ofFn (A i)

private def rows (n : ℕ) : List (Fin n ⊕ Fin n) :=
  List.ofFn Sum.inl ++ List.ofFn Sum.inr

private def coeff (A : Square n) : Matrix (Fin n ⊕ Fin n) (Fin n) ℚ :=
  of fun i j => Sum.elim (fun k => A k j) (fun k => -A k j) i

private def rhs (b : Fin n → ℚ) : Fin n ⊕ Fin n → ℚ :=
  Sum.elim b fun i => -b i

private theorem table_eq (A : Square n) (b : Fin n → ℚ) :
    program (pack A) (List.ofFn b) = table (rows n) (List.finRange n) (coeff A) (rhs b) 0 := by
  simp only [program,pack,table,rows,List.map_append,List.map_ofFn,List.length_ofFn,negate,
    Function.comp_def, ← List.ofFn_eq_map, coeff, rhs, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_def,List.ofFn_const]
  rfl

private theorem feasible_iff (A : Square n) (b x : Fin n → ℚ) :
    Feasible (coeff A) (rhs b) (DenseLP.cast x) ↔ A *ᵥ x = b := by
  have h (i : Fin n) : ((A *ᵥ x) i : ℝ) = ∑ j, (A i j : ℝ) * (x j : ℝ) := by
    simp [Matrix.mulVec,dotProduct]
  constructor
  · intro hf
    funext i
    apply Rat.cast_injective (α := ℝ)
    apply le_antisymm
    · rw [h]
      exact hf (.inl i)
    · have hh := hf (.inr i)
      simp only [coeff,of_apply,Sum.elim_inr,rhs,DenseLP.cast,Rat.cast_neg,neg_mul,
        Finset.sum_neg_distrib,neg_le_neg_iff] at hh
      rw [h]
      exact hh
  intro hx
  rw [hx] at h
  rintro (i|i)
  · exact (h i).symm.le
  · simp only [coeff,of_apply,Sum.elim_inr,rhs,DenseLP.cast,Rat.cast_neg,neg_mul,
      Finset.sum_neg_distrib,neg_le_neg_iff]
    exact (h i).le

theorem linear_eq (P : Machine) (A : Square n) (b : Fin n → ℚ) (ha : A.det ≠ 0) :
    linear P (pack A) (List.ofFn b) = List.ofFn (A⁻¹ *ᵥ b) := by
  have hrows : (rows n).Nodup := List.nodup_append.mpr
    ⟨List.nodup_ofFn.mpr Sum.inl_injective, List.nodup_ofFn.mpr Sum.inr_injective,
      by simp [List.mem_ofFn]⟩
  have hall (i) : i ∈ rows n := by cases i <;> simp [rows,List.mem_ofFn]
  have hunit := isUnit_iff_ne_zero.mpr ha
  have hf := (feasible_iff A b (A⁻¹ *ᵥ b)).mpr (by rw [mulVec_mulVec, mul_nonsing_inv _ hunit,
    one_mulVec])
  obtain ⟨z,_,he,hz,_⟩ := ordered_dual P _ (List.finRange n) (coeff A) (rhs b) 0 hrows hall
    (List.nodup_finRange _) List.mem_finRange ⟨_,hf⟩ ⟨0,fun x _ => by simp [obj]⟩
  have hsol : A⁻¹ *ᵥ b = z := by
    rw [← (feasible_iff A b z).mp hz,mulVec_mulVec,nonsing_inv_mul _ hunit,one_mulVec]
  rw [linear,table_eq,he,hsol,List.ofFn_eq_map]

theorem column_eq (P : Machine) (A : Square n) (ha : A.det ≠ 0) (j : Fin n) :
    column P (pack A) j.val = List.ofFn (A⁻¹.col j) := by
  have hu : unitVec n j.val = List.ofFn (Pi.single j (1 : ℚ)) := by
    rw [unitVec,Runtime.tabulate_eq]
    refine congrArg List.ofFn (funext fun i => ?_)
    simp only [beq_iff_eq,Fin.val_inj,Pi.single_apply]
  rw [column, show (pack A).length = n from List.length_ofFn, hu, linear_eq P A _ ha,
    mulVec_single_one]

end ThinTrees.RuntimeDet
