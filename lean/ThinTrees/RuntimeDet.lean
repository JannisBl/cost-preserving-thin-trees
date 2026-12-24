module

public import ThinTrees.RuntimeDetSolve

@[expose] public section

/-! # Polynomial bit time for positive definite rational determinants

For each trailing principal submatrix, solve against the first unit
vector. Its first solution coordinate is the ratio of the next principal
determinant to the current one. Multiply the reciprocals. The empty
matrix gives the empty product. The same LP machine is used for every
solve, including ones on malformed inputs where the determinant
specification makes no assertion.
-/

namespace ThinTrees.RuntimeDet
open DenseLP DenseLP.Binary Matrix
open Turing.MultiTapeTM ComputableInPolyTime

def trailing (A : Mat) (k : ℕ) : Mat :=
  (A.drop k).map (fun r => r.drop k)

def pivot (P : Machine) (A : Mat) : ℚ := ((column P A 0).headD 0)⁻¹

def determinant (P : Machine) (A : Mat) : ℚ :=
  ((List.range A.length).map fun i => pivot P (trailing A i)).prod

/-- All inverse columns in column-major order. -/
def inverseCols (P : Machine) (A : Mat) : Mat :=
  (List.range A.length).map (column P A)

variable {n : ℕ} (P : Machine)

theorem trailing_zero (A : Mat) : trailing A 0 = A := by simp [trailing]

theorem trailing_succ (A : Square (n+1)) (k : ℕ) :
    trailing (pack A) (k+1) = trailing (pack (A.submatrix Fin.succ Fin.succ)) k := by
  have h : (pack A).tail.map List.tail = pack (A.submatrix Fin.succ Fin.succ) := by
    rw [pack, List.ofFn_succ, List.tail_cons,pack,List.map_ofFn]
    refine congrArg List.ofFn (funext fun i => ?_)
    rw [Function.comp_apply,List.ofFn_succ,List.tail_cons]
    rfl
  rw [trailing,trailing,← List.drop_tail,← h,← List.map_drop,List.map_map]
  simp only [Function.comp_def, List.drop_tail]

theorem determinant_succ (A : Square (n+1)) :
    determinant P (pack A) =
      pivot P (pack A) * determinant P (pack (A.submatrix Fin.succ Fin.succ)) := by
  simp only [determinant,show (pack A).length = n+1 from List.length_ofFn,
    show (pack (A.submatrix Fin.succ Fin.succ)).length = n from List.length_ofFn]
  rw [List.range_succ_eq_map,List.map_cons,List.prod_cons,trailing_zero,List.map_map]
  simp only [Function.comp_def, Nat.succ_eq_add_one,trailing_succ]

theorem det_ne_zero (A : Square n) (ha : (A.map (fun q => (q : ℝ))).PosDef) : A.det ≠ 0 := by
  have h := ha.det_pos
  rw [← Rat.cast_det] at h
  exact ne_of_gt (by exact_mod_cast h)

theorem pivot_eq (A : Square (n+1)) (ha : A.det ≠ 0) :
    pivot P (pack A) = ((A.det)⁻¹ * (A.submatrix Fin.succ Fin.succ).det)⁻¹ := by
  have h := column_eq P A ha 0
  rw [pivot, show column P (pack A) 0 = _ from h,List.ofFn_succ]
  change ((A⁻¹) 0 0)⁻¹ = _
  simp [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.adjugate_fin_succ_eq_det_submatrix,
    Fin.succAbove_zero]

theorem determinant_eq (A : Square n) (ha : (A.map (fun q => (q : ℝ))).PosDef) :
    determinant P (pack A) = A.det := by
  induction n with
  | zero => rw [det_isEmpty]; simp [determinant,pack]
  | succ n ih =>
    let D := A.submatrix Fin.succ Fin.succ
    have hd : (D.map (fun q => (q : ℝ))).PosDef :=
      ha.submatrix (Fin.succ_injective _)
    rw [determinant_succ,pivot_eq _ _ (det_ne_zero A ha),ih D hd, _root_.mul_inv_rev, inv_inv,
      mul_comm, ← mul_assoc, mul_inv_cancel₀ (det_ne_zero D hd),one_mul]

theorem inverseCols_eq (A : Square n) (ha : A.det ≠ 0) :
    inverseCols P (pack A) = pack ((A⁻¹)ᵀ) := by
  rw [inverseCols,show (pack A).length = n from List.length_ofFn,Runtime.tabulate_eq]
  exact congrArg List.ofFn (funext fun i => column_eq P A ha i)

theorem trailing_time : ComputableInPolyTime (fun p : Mat × ℕ => trailing p.1 p.2)
    (encProd encMat encUnary) encMat := by
  have hk := snd encMat encUnary
  exact mapWithInput (f := fun (p : Mat × ℕ) (v : List ℚ) => v.drop p.2)
    (listDropWithInput (fst _ _) hk) (listDropWithInput (snd _ _) (hk.comp (fst _ _)))

theorem pivot_time : ComputableInPolyTime (pivot P) encMat encRat :=
  rat_inv.comp (listHeadDWithInput (column_time P id' (const 0)) (const 0))

theorem determinant_time : ComputableInPolyTime (determinant P) encMat encRat :=
  rat_prod.comp (listTabulate (g := fun A i => pivot P (trailing A i))
    (length_list encVec) ((pivot_time P).comp trailing_time))

theorem inverseCols_time : ComputableInPolyTime (inverseCols P) encMat encMat :=
  listTabulate (g := column P) (length_list encVec) (column_time P (fst _ _) (snd _ _))

end ThinTrees.RuntimeDet
