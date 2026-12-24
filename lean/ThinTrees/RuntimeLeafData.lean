module

public import ThinTrees.RuntimeBasicData
public import ThinTrees.RuntimeCutMasks
public import ThinTrees.DensePrice

@[expose] public section

/-! # Ordered row and column data for a leaf of the capped product LP

Use lexicographic order on tuples and left-to-right order on sums.
The six row families are nonnegativity, endpoint support, edge mass,
vertex capacity, normalization and forced-zero edges. Every row occurs
with both orientations, including the disabled rows.
-/

namespace ThinTrees.Runtime.LeafLP
open CostLP Marginal
open Turing.MultiTapeTM ComputableInPolyTime

abbrev Input := GraphData × List Bool × List ℚ × List ℚ
abbrev encInput := encProd encGraphData (encProd encBits
  (encProd DenseLP.Binary.encVec DenseLP.Binary.encVec))

abbrev Slot := ℕ × ℕ × ℕ
abbrev encPair := encProd encUnary encUnary
abbrev encSlot := encProd encUnary encPair
abbrev Row := (ℕ × Slot) × Bool
abbrev encRow := encProd (encProd encUnary encSlot) encBool

def slots (n m : ℕ) : List Slot :=
  (List.range n).product ((List.range m).product (List.range n))

def rowIds (n m : ℕ) : List (ℕ × Slot) :=
  let vs := List.range n
  let es := List.range m
  (slots n m).map (fun t => (0,t)) ++
    ((slots n m).map (fun t => (1,t)) ++
      ((vs.product es).map (fun p => (2,p.1,p.2,0)) ++
        ((vs.product vs).map (fun p => (3,p.1,0,p.2)) ++
          ([(4,0,0,0)] ++ es.map (fun i => (5,0,i,0))))))

def rows (n m : ℕ) : List Row := (rowIds n m).product [false,true]

section Ordering

structure Order (A : Type) where
  elems : List A
  nodup : elems.Nodup
  all : ∀ a, a ∈ elems

namespace Order

def fin (n : ℕ) : Order (Fin n) := ⟨List.finRange n,List.nodup_finRange n,List.mem_finRange⟩
def one : Order Unit := ⟨[()],by simp,by simp⟩
def both : Order Bool := ⟨[false,true],by simp,by decide⟩

variable {A B : Type} (a : Order A) (b : Order B)

def prod : Order (A × B) :=
  ⟨a.elems.product b.elems, a.nodup.product b.nodup, fun p =>
    List.mem_product.mpr ⟨a.all p.1,b.all p.2⟩⟩

def sum : Order (A ⊕ B) :=
  ⟨a.elems.map Sum.inl ++ b.elems.map Sum.inr, List.nodup_append.mpr
    ⟨a.nodup.map Sum.inl_injective,b.nodup.map Sum.inr_injective,by simp⟩,by
     rintro (i|j) <;> simp [a.all,b.all]⟩

theorem sum_map {C : Type} (f : A ⊕ B → C) :
    (a.sum b).elems.map f = a.elems.map (fun i => f (.inl i)) ++
      b.elems.map (fun j => f (.inr j)) := by
  simp only [sum,List.map_append,List.map_map,Function.comp_def]

theorem prod_map {C D : Type} (f : A → C) (g : B → D) :
    (a.prod b).elems.map (fun p => (f p.1,g p.2)) = (a.elems.map f).product (b.elems.map g) := by
  simp only [prod,List.product,List.flatMap_map,List.map_flatMap,List.map_map,Function.comp_def]

theorem fin_map (n : ℕ) : (fin n).elems.map Fin.val = List.range n := by
  apply List.ext_getElem (by simp [fin])
  intros
  simp [fin]

end Order

def slotsOrder (n m : ℕ) : Order (Table.Slot n m) :=
  (Order.fin n).prod ((Order.fin m).prod (Order.fin n))

def idsOrder (n m : ℕ) : Order (Table.Index n m) :=
  let vs := Order.fin n
  let es := Order.fin m
  let js := slotsOrder n m
  js.sum (js.sum ((vs.prod es).sum ((vs.prod vs).sum (Order.one.sum es))))

def rowsOrder (n m : ℕ) : Order (Table.Index n m × Bool) :=
  (idsOrder n m).prod Order.both

variable {n m : ℕ}

def slot (s : Table.Slot n m) : Slot := (s.1.val,s.2.1.val,s.2.2.val)

def rowId : Table.Index n m → ℕ × Slot
  | .inl s => (0,slot s)
  | .inr (.inl s) => (1,slot s)
  | .inr (.inr (.inl p)) => (2,p.1.val,p.2.val,0)
  | .inr (.inr (.inr (.inl p))) => (3,p.1.val,0,p.2.val)
  | .inr (.inr (.inr (.inr (.inl _)))) => (4,0,0,0)
  | .inr (.inr (.inr (.inr (.inr e)))) => (5,0,e.val,0)

def row (i : Table.Index n m × Bool) : Row := (rowId i.1,i.2)

theorem slots_spec (n m : ℕ) : slots n m = (slotsOrder n m).elems.map slot := by
  unfold slots slotsOrder slot
  rw [Order.prod_map (Order.fin n) ((Order.fin m).prod (Order.fin n)) Fin.val
    (fun p => (p.1.val,p.2.val)),Order.prod_map _ _ Fin.val Fin.val]
  simp only [Order.fin_map]

theorem rowIds_spec (n m : ℕ) : rowIds n m = (idsOrder n m).elems.map rowId := by
  have h (l : ℕ) : (List.range n).product (List.range l) =
      ((Order.fin n).prod (Order.fin l)).elems.map (fun p => (p.1.val,p.2.val)) := by
    rw [Order.prod_map,Order.fin_map,Order.fin_map]
  simp only [rowIds,idsOrder,Order.sum_map,slots_spec,h,List.map_map,Function.comp_def,rowId]
  rw [← Order.fin_map m,List.map_map]
  rfl

theorem rows_spec (n m : ℕ) : rows n m = (rowsOrder n m).elems.map row := by
  have h := Order.prod_map (idsOrder n m) Order.both rowId id
  rw [List.map_id,← rowIds_spec] at h
  exact h.symm

end Ordering

end ThinTrees.Runtime.LeafLP
