module

public import ThinTrees.RuntimePSD

@[expose] public section

/-! # Transporting a separating vector in the prescribed order

The pivot order matters for ties. Transport both the order and the
matrix along the same equivalence, including in the zero-pivot branch. -/

namespace ThinTrees.RuntimePSD
open Optimization.Symmetric Matrix RuntimeDet
open scoped Classical

variable {n : ℕ} {V : Type} [Fintype V] [DecidableEq V] (e : V ≃ Fin n)

omit [Fintype V] in
lemma basis_perm (i : V) : basis (e i) = basis i ∘ e.symm := by
  ext j
  simp [basis,Pi.single_apply,e.symm_apply_eq]

omit [Fintype V] [DecidableEq V] in
lemma schur_perm (A : Matrix V V ℚ) (i : V) :
    schur (A.submatrix e.symm e.symm) (e i) = (schur A i).submatrix e.symm e.symm := by
  ext j k
  simp [schur,Matrix.vecMulVec_apply,Matrix.row_apply]

omit [Fintype V] in
lemma off_perm (A : Matrix V V ℚ) (i j : V) :
    offDiagonal (A.submatrix e.symm e.symm) (e i) (e j) = offDiagonal A i j ∘ e.symm := by
  ext k
  simp [offDiagonal,basis_perm e]

omit [DecidableEq V] in
lemma mul_perm (A : Matrix V V ℚ) (v : V → ℚ) :
    A.submatrix e.symm e.symm *ᵥ (v ∘ e.symm) = (A *ᵥ v) ∘ e.symm := by
  ext j
  exact e.symm.sum_comp (fun k => A (e.symm j) k * v k)

lemma lift_perm (A : Matrix V V ℚ) (i : V) (v : V → ℚ) :
    lift (A.submatrix e.symm e.symm) (e i) (v ∘ e.symm) = lift A i v ∘ e.symm := by
  rw [lift,mul_perm,basis_perm]
  ext j
  simp [lift]

theorem permute (l : List V) (A : Matrix V V ℚ) :
    eliminate (l.map e) (A.submatrix e.symm e.symm) =
      (eliminate l A).map (fun v => v ∘ e.symm) := by
  induction l generalizing A with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons,eliminate,submatrix_apply,Equiv.symm_apply_apply]
    by_cases hn : A i i < 0
    · simp only [ite_eq_left hn,basis_perm,Option.map_some]
    rw [ite_eq_right hn,ite_eq_right hn]
    by_cases hz : A i i = 0
    · simp only [ite_eq_left hz,List.find?_map,Function.comp_def,
        Equiv.symm_apply_apply]
      cases l.find? (fun j => decide (A i j ≠ 0)) with
      | none => exact ih A
      | some j => exact congrArg some (off_perm e A i j)
    simp only [ite_eq_right hz,schur_perm,ih]
    cases eliminate l (schur A i) <;> simp only [Option.map_none,Option.map_some,lift_perm]

omit [DecidableEq V] in
theorem test_eq (P : DenseLP.Machine) (e : V ≃ Fin n) (A : Matrix V V ℚ) (h : A.IsHermitian) :
    run P (pack (A.submatrix e.symm e.symm),Finset.univ.toList.map (fun i => (e i).val)) =
      output ((RationalPSD.test A).map (fun v => v ∘ e.symm)) := by
  have he := run_eq P (Finset.univ.toList.map e) (h.submatrix e.symm)
  rw [@permute n V _ (Classical.typeDecidableEq V) e,List.map_map] at he
  exact he

end ThinTrees.RuntimePSD
