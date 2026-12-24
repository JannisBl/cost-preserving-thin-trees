module

public import ThinTrees.RuntimeDeletionOrder

@[expose] public section

/-! # From unit coefficient lists to the binary LP

Duplicating the rows with both flags supplies the reverse inequality
for each equality. A nonnegative variable is handled as a one-sided
constraint with that column alone on the right.
-/

namespace ThinTrees.Runtime.Deletion
open Site Site.Demand
open LeafLP (Order)

variable {r e : ℕ} (T : Table (Col r e) (Idx r e))

def row : Col r e ⊕ Idx r e → Sparse :=
  Sum.elim (fun v => nonnegative (code v)) (fun i => sparse (T.rows i))

def oriented (i : (Col r e ⊕ Idx r e) × Bool) := (row T i.1,i.2)

open scoped Classical in
theorem counted {V : Type} (f : V → Code) (hf : Function.Injective f) (vs : List V) (v : V) :
    (vs.map f).count (f v) = vs.count v :=
  List.count_map_of_injective vs f hf v

theorem entry_spec (i : (Col r e ⊕ Idx r e) × Bool) (j : Col r e) :
    entry (oriented T i) (code j) = T.matrix i j := by
  rcases i with ⟨u|k,b⟩
  · simp [entry,oriented,row,nonnegative,signed,Table.matrix,Table.coefficient,Table.sign,
      List.count_cons,code_injective.eq_iff]
    split <;> simp
  simp only [entry,oriented,row,Sum.elim_inr,sparse,signed,Table.matrix,Matrix.of_apply,
    Table.sign,Table.coefficient]
  rw [counted code code_injective,counted code code_injective]
  rfl

theorem rhs_spec (i : (Col r e ⊕ Idx r e) × Bool) : rhs (oriented T i) = T.bounds i := by
  rcases i with ⟨u|k,b⟩
  · simp [rhs,oriented,row,nonnegative,Table.rhs,Table.bounds]
  rfl

variable {n m N t : ℕ} {P : Site n m} (M : Demand P N) (A : Tails P t) (D : Deleted P)

theorem oriented_spec :
    (((cols (P.rank+1) P.ne).elems.map code).map nonnegative ++ rows (input M A) (deleted D)).product
      [false,true] = (tests (P.rank+1) P.ne).elems.map (oriented (instanceLP M A D)) := by
  have h := Order.prod_map ((cols (P.rank+1) P.ne).sum (idx (P.rank+1) P.ne)) Order.both
    (row (instanceLP M A D)) id
  rw [List.map_id,Order.sum_map] at h
  rw [rows_spec,List.map_map]
  exact h.symm

theorem program_spec :
    let T := instanceLP M A D
    program (input M A) (deleted D) = DenseLP.Binary.table
      (tests (P.rank+1) P.ne).elems (cols (P.rank+1) P.ne).elems T.matrix T.bounds T.prices := by
  have h1 : (input M A).1 = P.rank+1 := rfl
  have h2 : (input M A).2.2.1.length = P.ne := List.length_ofFn
  simp only [program,h1,h2,columns_spec,oriented_spec,prices_spec]
  simp only [List.map_map,Function.comp_def,
    entry_spec,rhs_spec,DenseLP.Binary.table]

end ThinTrees.Runtime.Deletion
