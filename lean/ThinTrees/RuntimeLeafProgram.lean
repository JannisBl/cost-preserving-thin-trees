module

public import ThinTrees.RuntimeLeafData

@[expose] public section

/-! # Filling the capped leaf LP

The input graph contains a binary vertex count and both endpoints of
each edge. The table below uses only list iteration, indexed lookups,
tests of indices and arithmetic on the given rationals.
-/

namespace ThinTrees.Runtime.LeafLP
open CostLP Marginal
open DenseLP.Binary (Instance encInstance encVec table)

def scale (u : Row) : ℚ :=
  if u.2 then (if u.1.1 = 3 then 0 else -1) else (if u.1.1 = 0 then 0 else 1)

def rhs (n : ℕ) (u : Row) : ℚ :=
  scale u * (if u.1.1 = 3 then 1 else if u.1.1 = 4 then 1 - (n:ℚ) else 0)

def edge (Z : List Bool) (u : Row) (i : ℕ) : ℚ :=
  let t := u.1.1
  let e := u.1.2.2.1
  if (t = 2 ∧ i = e) ∨ t = 4 ∨ (t = 5 ∧ i = e ∧ Z.getD i false = true)
    then -scale u else 0

def aux (g : GraphData) (u : Row) (a : Slot) : ℚ :=
  let t := u.1.1
  let s := u.1.2
  let p := g.2.getD s.2.1 (0,0)
  let v := s.2.2
  if ((t = 0 ∨ (t = 1 ∧ (v = s.1 ∨ (v ≠ p.1 ∧ v ≠ p.2)))) ∧ a = s) ∨
     (t = 2 ∧ a.1 = s.1 ∧ a.2.1 = s.2.1) ∨ (t = 3 ∧ a.1 = s.1 ∧ a.2.2 = v)
    then scale u else 0

def program (x : Input) : Instance :=
  let n := vertices (x.1,x.2.2.1)
  let m := x.2.2.1.length
  let rs := rows n m
  let js := slots n m
  let es := List.range m
  let zeros := js.map (fun _ => (0:ℚ))
  (rs.map (fun u => es.map (edge x.2.1 u) ++ js.map (aux x.1 u)) ++
    es.map (fun e => es.map (fun i => if i = e then (1:ℚ) else 0) ++ zeros),
    rs.map (rhs n) ++ x.2.2.1, x.2.2.2.map Neg.neg ++ zeros)

section Correctness
variable {n m : ℕ} (G : Graph n m) (Z : Label m)

theorem scale_spec (i : Table.Index n m × Bool) :
    scale (row i) = Table.orient (Table.leafRow G Z i.1).sense i.2 := by
  rcases i with ⟨(a|⟨r,e,v⟩|⟨r,e⟩|⟨r,v⟩|w|e),d⟩ <;> cases d <;> rfl

theorem rhs_spec (b : QVector m) (i : Table.Index n m × Bool) :
    rhs n (row i) = (Table.leaf G Z).bounds b (.inl i) := by
  unfold rhs
  rw [scale_spec G Z]
  rcases i with ⟨(a|⟨r,e,v⟩|⟨r,e⟩|⟨r,v⟩|w|e),d⟩ <;>
    simp [row,rowId,Table.bounds,Table.leaf,Table.leafRow]

theorem edge_spec (i : Table.Index n m × Bool) (j : Fin m) :
    edge (maskOf Z) (row i) j.val = (Table.leaf G Z).matrix (.inl i) (.inl j) := by
  change _ = if j ∈ (Table.leafRow G Z i.1).edges
    then -Table.orient (Table.leafRow G Z i.1).sense i.2 else 0
  unfold edge
  rw [scale_spec G Z]
  rcases i with ⟨(a|⟨r,e,v⟩|⟨r,e⟩|⟨r,v⟩|w|e),d⟩ <;>
    simp [row,rowId,slot,Table.leafRow,Fin.val_inj,maskOf]
  by_cases h : j = e
  · subst j
    split_ifs <;> simp_all
  · split_ifs <;> simp_all

theorem matrix_aux (T : Table m) [inst : DecidableEq T.Aux] (i : T.RowId × Bool) (j : T.Aux) :
    T.matrix (.inl i) (.inr j) = if j ∈ (T.row i.1).aux
      then Table.orient (T.row i.1).sense i.2 else 0 := by
  simp only [Table.matrix,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr]
  split_ifs <;> rfl

theorem aux_spec (i : Table.Index n m × Bool) (j : Table.Slot n m) :
    aux (graph G) (row i) (slot j) = (Table.leaf G Z).matrix (.inl i) (.inr j) := by
  refine Eq.trans ?_ (matrix_aux (Table.leaf G Z)
    (inst := inferInstanceAs (DecidableEq (Table.Slot n m))) i j).symm
  change _ = if j ∈ (Table.leafRow G Z i.1).aux
    then Table.orient (Table.leafRow G Z i.1).sense i.2 else 0
  unfold aux
  rw [scale_spec G Z]
  rcases j with ⟨a,b,c⟩
  rcases i with ⟨(⟨r,e,v⟩|⟨r,e,v⟩|⟨r,e⟩|⟨r,v⟩|w|e),d⟩ <;>
    simp [row,rowId,slot,Table.leafRow,Fin.val_inj,
      graph,Finset.mem_map]
  all_goals split_ifs <;> simp_all


theorem program_spec (b c : QVector m) (hn : n ≤ m+1) :
    let T := Table.leaf G Z
    ∃ (is : List (T.RowId × Bool)) (js : List T.Aux), is.Nodup ∧ (∀ i, i ∈ is) ∧
    js.Nodup ∧ (∀ j, j ∈ js) ∧ program (graph G,maskOf Z,List.ofFn b,List.ofFn c) =
      table (is.map Sum.inl ++ List.ofFn Sum.inr) (List.ofFn Sum.inl ++ js.map Sum.inr)
        T.matrix (T.bounds b) (T.prices c) := by
  refine ⟨(rowsOrder n m).elems,(slotsOrder n m).elems,
    (rowsOrder n m).nodup,(rowsOrder n m).all,
    (slotsOrder n m).nodup,(slotsOrder n m).all,?_⟩
  have hv : vertices (graph G,List.ofFn b) = n := vertices_point G b hn
  simp only [program,hv,List.length_ofFn,rows_spec,slots_spec,table,List.map_append,
    List.map_ofFn,List.map_map,Function.comp_def,tabulate_eq,edge_spec G Z,aux_spec G Z,
    rhs_spec G Z b,Fin.val_inj]
  simp only [Table.Rows,Table.Cols,Table.leaf,List.map_map,Function.comp_def]
  rfl

end Correctness

end ThinTrees.Runtime.LeafLP
