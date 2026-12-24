module

public import ThinTrees.ExecFaceRow

@[expose] public section

/-! # Ordered matrix blocks and penalties for a prefix of the history -/

namespace ThinTrees.Runtime.Attempt
open Turing.MultiTapeTM Refined
open DenseLP.Binary (encVec)
open Series (Family encFamily)

abbrev Entry := Family × List ℚ
abbrev encEntry := encProd encFamily encVec
abbrev Rows := List Entry
abbrev encRows := encList encEntry

variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
    {P : Pool T} (L : LeafLP.Order P.Edge)

def entry (r : Row P) : Entry := (Series.pack L r.blocks,L.elems.map r.penalty)
def rows (H : History P) (j : ℕ) : Rows :=
  (List.range j).map fun k => entry L (H k)

theorem rows_length (H : History P) (j : ℕ) : (rows L H j).length = j := by
  simp [rows]

theorem rows_blocks (H : History P) (j : ℕ) :
    (rows L H j).map Prod.fst = Series.history L H j := by
  simp only [rows,List.map_map]
  rfl

theorem rows_succ (H : History P) (j : ℕ) :
    rows L H (j+1) = rows L H j ++ [entry L (H j)] := by
  simp [rows,List.range_succ]

theorem entry_form (r : Row P) :
    (entry L r).1.headD [] = Deletion.Metric.table r.form := rfl

end ThinTrees.Runtime.Attempt
