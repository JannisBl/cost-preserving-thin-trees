module

public import ThinTrees.ExecSigningLap

@[expose] public section

/-! # Rational principal elimination on binary matrices

For a pivot i solve on the first i rows, then pad with zeros. The explicit
equivalence below identifies these positions with the strict lower interval
used in the abstract elimination proof, including the first empty system. -/

namespace ThinTrees.ExecSigning
open ThinTrees.Runtime RuntimeDet DenseLP.Binary Matrix Finset
open Runtime.Deletion.Metric (read)

def leading (a : Mat) (i : ℕ) : Mat :=
  (List.range i).map fun j => (List.range i).map fun k => read a j k

def rhs (a : Mat) (i : ℕ) :=
  (List.range i).map fun j => read a j i

variable (P : DenseLP.Machine)

def line (a : Mat) (i : ℕ) :=
  let v := linear P (leading a i) (rhs a i)
  (List.range a.length).map fun j =>
    (if j = i then (1:ℚ) else 0) - if j < i then v.getD j 0 else 0

def quadratic (a : Mat) (v : List ℚ) :=
  ((List.range a.length).map fun i => v.getD i 0 *
    ((List.range a.length).map fun j => read a i j * v.getD j 0).sum).sum

def inner (v : List ℚ) (g : GraphData) (e : ℕ) :=
  ((List.range v.length).map fun j => v.getD j 0 * edge g e j).sum

def coord (g : GraphData) (a : Mat) (w : ℚ) (e i : ℕ) : ℚ × ℚ :=
  let v := line P a i
  (inner v g e,w / quadratic a v / 2)

def block (g : GraphData) (a : Mat) (w : ℚ) (e : ℕ) :=
  (List.range a.length).map (coord P g a w e)

variable {n m : ℕ} {A : Square n} {G : Graph (n+1) m}

def lower (i : Fin n) : Fin i.val ≃ ↥(Iio i) where
  toFun j := ⟨⟨j.val,j.isLt.trans i.isLt⟩,mem_Iio.mpr j.isLt⟩
  invFun j := ⟨j.val.val,(show j.val < i from mem_Iio.mp j.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem solve_eq (ha : (Frame.Elimination.castM A).PosDef) (i : Fin n) :
    linear P (leading (pack A) i.val) (rhs (pack A) i.val) =
      List.ofFn (fun j => Frame.Elimination.sol A i (lower i j)) := by
  let M := Frame.Elimination.minor A i
  let r := lower i
  let w := fun j : ↥(Iio i) => A j i
  have ls {X : Type} (v : Fin n → X) (d : X) (j : Fin i.val) :
      (List.ofFn v).getD j.val d = v (r j).val := lookup v d (r j).val
  have he : leading (pack A) i.val = pack (M.submatrix r r) := by
    simp only [leading,pack,tabulate_eq,Deletion.Metric.read,ls]
    rfl
  have hw : rhs (pack A) i.val = List.ofFn (w ∘ r) := by
    simp only [rhs,pack,tabulate_eq,Deletion.Metric.read,ls,lookup]
    rfl
  have hM : M.PosDef := (Frame.Elimination.pos _ ha).submatrix Subtype.val_injective
  rw [he,hw,linear_eq P _ _ (hM.submatrix r.injective).det_pos.ne',inv_submatrix_equiv,
    submatrix_mulVec_equiv,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id]
  rfl

theorem line_eq (ha : (Frame.Elimination.castM A).PosDef) (i : Fin n) :
    line P (pack A) i.val = List.ofFn (Frame.Elimination.row A i) := by
  simp only [line,solve_eq P ha,show (pack A).length = n from List.length_ofFn,tabulate_eq]
  refine congrArg List.ofFn (funext fun j => ?_)
  simp only [Frame.Elimination.row,Pi.sub_apply,Pi.single_apply,Fin.val_inj,Frame.Elimination.pad]
  by_cases h : j < i
  · rw [ite_eq_left (show j.val < i.val from h), dite_eq_left (mem_Iio.mpr h)]
    exact congrArg (fun v => (if j = i then (1:ℚ) else 0)-v)
      (lookup _ 0 (⟨j.val,h⟩ : Fin i.val))
  rw [ite_eq_right (show ¬ j.val < i.val from h),dite_eq_right (mt mem_Iio.mp h)]

lemma quadratic_eq (A : Square n) (v : Fin n → ℚ) :
    quadratic (pack A) (List.ofFn v) = v ⬝ᵥ A *ᵥ v := by
  simp only [quadratic,pack,List.length_ofFn,tabulate_eq,List.sum_ofFn,Deletion.Metric.read,
    lookup,dotProduct,Matrix.mulVec]

lemma inner_eq (v : Fin n → ℚ) (e : Fin m) :
    inner (List.ofFn v) (graph G) e.val = v ⬝ᵥ Frame.edge G ℚ e := by
  simp only [inner,List.length_ofFn,tabulate_eq,List.sum_ofFn,lookup,edge_eq,dotProduct]

theorem block_eq (ha : (Frame.Elimination.castM A).PosDef) (w : ℚ) (e : Fin m) :
    block P (graph G) (pack A) w e.val =
      List.ofFn fun i => (Frame.Elimination.row A i ⬝ᵥ Frame.edge G ℚ e,
        w / Frame.Elimination.pivot A i / 2) := by
  simp only [block,show (pack A).length = n from List.length_ofFn,tabulate_eq,coord,
    line_eq P ha,inner_eq,quadratic_eq,Frame.Elimination.pivot]

end ThinTrees.ExecSigning
