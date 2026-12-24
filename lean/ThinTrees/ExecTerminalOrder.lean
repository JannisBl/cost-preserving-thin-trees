module

public import ThinTrees.RuntimePresentation

@[expose] public section

/-! # Rows, pivots and variable indices of the grounded SDP

Active labels are sorted by original edge index. List products fix
the endpoint and triangle orders. The chart restores skipped entries
by zero, including triples with repeated positions. -/

namespace ThinTrees.ExecTerminal
open Midpoint Midpoint.SDP Midpoint.SDP.Ellipsoid RuntimeTerminal
open Marginal
open ThinTrees.Runtime (maskOf)
open Runtime.PrizeWalk (Token token encToken)
open Runtime.PrizeRows (labelOrder)
open Runtime.LeafLP (Order)
open RuntimeRetained (V Coord)
open Turing.MultiTapeTM

variable {A : Type} [Fintype A] (a : Order A)

lemma order_size : a.elems.length = Fintype.card A := by
  classical
  have h : a.elems.toFinset = Finset.univ := by ext; simp [a.all]
  rw [← List.toFinset_card_of_nodup a.nodup,h,Finset.card_univ]

noncomputable def orderEquiv : Fin (Fintype.card A) ≃ A :=
  (finCongr (order_size a).symm).trans
    (Equiv.ofBijective a.elems.get ⟨List.nodup_iff_injective_get.mp a.nodup,
      fun i => List.mem_iff_get.mp (a.all i)⟩)

lemma order_list : List.ofFn (orderEquiv a) = a.elems := by
  rw [← List.ofFn_get a.elems,List.ofFn_congr (order_size a)]
  rfl

lemma order_sum (f : A → ℚ) : (a.elems.map f).sum = ∑ i, f i := by
  rw [← order_list,List.map_ofFn,List.sum_ofFn]
  exact (orderEquiv a).sum_comp f

lemma order_rank {B : Type} [BEq B] [LawfulBEq B] {f : A → B}
    (hf : Function.Injective f) (i : A) :
    (a.elems.map f).idxOf (f i) = ((orderEquiv a).symm i).val := by
  rw [← order_list,List.map_ofFn]
  generalize he : (orderEquiv a).symm i = j
  have hi := (orderEquiv a).apply_symm_apply i
  rw [he] at hi
  have hs := List.nodup_ofFn_ofInjective (hf.comp (orderEquiv a).injective)
  have h := hs.idxOf_getElem j.val (by simp)
  simpa [Function.comp_def,hi] using h

variable {m : ℕ} (O : Label m)

def labels : Order ↥O :=
  ⟨List.ofFn (labelOrder O), List.nodup_ofFn_ofInjective (labelOrder O).injective,
    fun i => List.mem_ofFn.mpr ((labelOrder O).surjective i)⟩
def pivots : Order (V O) := (labels O).prod Order.both
def triples : Order (SDP.Triple (V O)) := (pivots O).prod ((pivots O).prod (pivots O))
def coords : Order (Coord O) := (labels O).sum (triples O)
def scalars : Order (Scalar (V O) ↥O) := (labels O).sum (coords O)

abbrev Tri := SDP.Triple Token
abbrev encTri := encProd encToken (encProd encToken encToken)
abbrev Slot := Bool × ℕ × Tri
abbrev encSlot := encProd encBool (encProd encUnary encTri)
abbrev Row := Bool × Slot
abbrev encRow := encProd encBool encSlot

def vertex (e : V O) : Token := token (Active.embed e)
def tri (t : SDP.Triple (V O)) : Tri := (vertex O t.1,vertex O t.2.1,vertex O t.2.2)

def del (i : ℕ) : Slot := (false,i,default)
def mulT (t : Tri) : Slot := (true,0,t)
def slot : Coord O → Slot
  | .inl e => del e.val.val
  | .inr t => mulT (tri O t)

def row : Scalar (V O) ↥O → Row
  | .inl i => (false,del i.val.val)
  | .inr t => (true,slot O t)

lemma vertex_injective : Function.Injective (vertex O) := by
  rintro ⟨i,j⟩ ⟨k,l⟩
  simp [vertex,token,Active.embed,Fin.val_inj]
lemma tri_injective : Function.Injective (tri O) := by
  rintro ⟨i,j,k⟩ ⟨u,v,w⟩
  simp [tri,(vertex_injective O).eq_iff]
lemma slot_injective : Function.Injective (slot O) := by
  rintro (i|t) (j|u) <;> simp [slot,del,mulT,Fin.val_inj,(tri_injective O).eq_iff]

abbrev ids := Runtime.Augmentation.edges
def vertices (s : List Bool) := (ids s).product [false,true]
def triangles (s : List Bool) := (vertices s).product ((vertices s).product (vertices s))
def slots (s : List Bool) := (ids s).map del ++ (triangles s).map mulT
def rowIds (s : List Bool) : List Row :=
  (ids s).map (fun i => (false,del i)) ++ (slots s).map (fun t => (true,t))

lemma ids_eq : ids (maskOf O) = (labels O).elems.map (fun i => i.val.val) := by
  rw [ids,Runtime.Augmentation.edges_mask,← Finset.listMap_orderEmbOfFin_finRange O rfl,
    List.map_map,← List.ofFn_eq_map]
  simp only [labels,List.map_ofFn]
  rfl

lemma vertices_eq : vertices (maskOf O) = (pivots O).elems.map (vertex O) := by
  rw [vertices,ids_eq,pivots]
  exact (Order.prod_map (labels O) Order.both (fun i => i.val.val) id).symm

lemma triangles_eq : triangles (maskOf O) = (triples O).elems.map (tri O) := by
  unfold triangles triples tri
  rw [vertices_eq,Order.prod_map (pivots O) ((pivots O).prod (pivots O)) (vertex O)
    (fun t => (vertex O t.1,vertex O t.2)),Order.prod_map (pivots O) (pivots O) (vertex O) (vertex O)]

lemma slots_eq : slots (maskOf O) = (coords O).elems.map (slot O) := by
  simp only [slots,ids_eq,triangles_eq,coords,Order.sum_map,List.map_map,Function.comp_def,slot]

lemma rows_eq : rowIds (maskOf O) = (scalars O).elems.map (row O) := by
  simp only [rowIds,ids_eq,slots_eq,scalars,Order.sum_map,List.map_map,Function.comp_def,row]

end ThinTrees.ExecTerminal
