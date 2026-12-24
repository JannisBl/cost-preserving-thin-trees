module

public import ThinTrees.RuntimeDeletionMenu

@[expose] public section

/-! # Distances and mark prices from a rational panel

The first matrix is the unlabelled block. Each further block carries its
two endpoints in the original graph. The same edge order is used when
reading the panel and reporting its price vector.
-/

namespace ThinTrees.Runtime.Deletion.Metric
open Form DenseLP.Binary Turing.MultiTapeTM ComputableInPolyTime
open LeafLP (Order)

abbrev Table := List (List ℚ)
abbrev Block := ℕ × ℕ × Table
abbrev Input := ℕ × ℕ × Table × List Block
abbrev encTable := encList encVec
abbrev encBlock := encProd encUnary (encProd encUnary encTable)
abbrev encInput := encProd encUnary (encProd encUnary (encProd encTable (encList encBlock)))

def read (A : Table) (i j : ℕ) := (A.getD i []).getD j 0
def unit (u i : ℕ) := if u = i+1 then (1:ℚ) else 0
def coord (u v i : ℕ) := unit u i - unit v i

def diagonal (n : ℕ) (A : Table) (u v : ℕ) :=
  ((List.range n).map fun i =>
    ((List.range n).map fun j => read A i j * (coord u v j * coord u v i)).sum).sum

def total (x : Input) : Table :=
  (List.range x.1).map fun i => (List.range x.1).map fun j =>
    read x.2.2.1 i j + (x.2.2.2.map fun b => read b.2.2 i j).sum

def distances (x : Input) : Table :=
  let A := total x
  (List.range (x.1+1)).map fun u => (List.range (x.1+1)).map fun v =>
    diagonal x.1 A u v + if u = v then 0 else Prices.epsilonQ x.1 x.2.1

def prices (x : Input) : List ℚ :=
  x.2.2.2.map fun b => (up x.2.1 1 12 : ℚ) * diagonal x.1 b.2.2 b.1 b.2.1

section Spec
variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  {P : Pool T} (L : Order P.Edge) (R : Prices.Data P)

def table (A : Fin n → Fin n → ℚ) : Table := List.ofFn fun i => List.ofFn (A i)

def data : Input := (n,t,table (R none),
  L.elems.map fun e => ((Prices.src P e).val,(Prices.dst P e).val,table (R (some e))))

theorem diag_eq (A : Fin n → Fin n → ℚ) (u v : Vertex n) :
    diagonal n (table A) u.val v.val = Prices.diagonal A u v := by
  simp only [diagonal,table,tabulate_eq,List.sum_ofFn,read,lookup,
    coord,unit,Prices.diagonal,Prices.coord,Prices.unitQ,Fin.ext_iff,Fin.val_succ]

theorem total_eq : total (data L R) = table (Prices.sumQ R) := by
  classical
  have h : L.elems.toFinset = Finset.univ := by ext; simp [L.all]
  simp only [total,data,tabulate_eq,read,table,lookup,List.map_map,Function.comp_def,
    ← List.sum_toFinset _ L.nodup,h]
  simp only [List.ofFn_injective.eq_iff]
  funext i
  apply congrArg List.ofFn
  funext j
  simp only [Prices.sumQ,Fintype.sum_option]

theorem distances_eq : distances (data L R) = table (Prices.distQ R) := by
  rw [distances,total_eq]
  change (List.range (n+1)).map _ = _
  simp only [data,tabulate_eq,diag_eq]
  unfold table
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  simp only [Prices.distQ,Fin.ext_iff]


theorem prices_eq : prices (data L R) = L.elems.map (Prices.priceQ R) := by
  simp only [prices,data,List.map_map,Function.comp_def,diag_eq]
  rfl

end Spec
end ThinTrees.Runtime.Deletion.Metric
