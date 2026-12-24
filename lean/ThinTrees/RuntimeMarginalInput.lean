module

public import ThinTrees.RuntimeBasicData
public import ThinTrees.RuntimeGraph
public import ThinTrees.RuntimeEllipsoid
public import ThinTrees.DenseMarginalRows

@[expose] public section

/-! # Binary marginal LP with the collected columns in their actual order

Each edge gives an equality. A normalization equality is placed first.
Both signs of each equality are passed to the LP, followed by the
negative unit rows for the nonnegativity constraints. An empty edge
set needs only the normalization and nonnegativity rows.
-/

namespace ThinTrees.RuntimeMarginal
open Marginal DenseLP DenseLP.Binary DenseLP.MarginalRows
open Turing.MultiTapeTM ComputableInPolyTime

abbrev Columns := List (List Bool)
abbrev encColumns := encList encBits

def equations (x : List ℚ) (cols : Columns) : List (List ℚ) :=
  cols.map (fun _ => 1) :: (List.range x.length).map fun i =>
    cols.map fun t => if t.getD i false then 1 else 0

def negativeUnits (cols : Columns) : List (List ℚ) :=
  cols.map fun t => cols.map fun u => if u = t then -1 else 0

def program (x : List ℚ) (cols : Columns) : Instance :=
  let a := equations x cols
  let b := 1 :: x
  let zeros := cols.map fun _ => (0:ℚ)
  (a ++ a.map negate ++ negativeUnits cols, b ++ negate b ++ zeros, zeros)

section Time

variable {X : Type} {enc : X ↪ List Bool} {x : X → List ℚ} {cols : X → Columns}

theorem equations_time (hx : ComputableInPolyTime x enc encVec)
    (hc : ComputableInPolyTime cols enc encColumns) :
    ComputableInPolyTime (fun i => equations (x i) (cols i)) enc (encList encVec) := by
  have hint : ComputableInPolyTime (fun z : ℕ × List Bool =>
      if z.2.getD z.1 false then (1:ℚ) else 0) (encProd encUnary encBits) encRat :=
    ComputableInPolyTime.ite (bitsGetDWithInput (snd _ _) (fst _ _) false) (const 1) (const 0)
  have hrow := mapWith hint (snd enc encUnary) (hc.comp (fst enc encUnary))
  exact cons' ((ComputableInPolyTime.map (const (encIn := encBits) (encOut := encRat) 1)).comp hc)
    (listTabulate (g := fun i j => (cols i).map fun t =>
      if t.getD j false then (1:ℚ) else 0) (length_list' hx) hrow)

theorem negativeUnits_time :
    ComputableInPolyTime negativeUnits encColumns (encList encVec) := by
  have hentry : ComputableInPolyTime (fun z : List Bool × List Bool =>
      if z.2 = z.1 then (-1:ℚ) else 0) (encProd encBits encBits) encRat :=
    ite_decide (decide_eq' (snd encBits encBits) (fst encBits encBits)) (const _) (const 0)
  have hrow := mapWith hentry (snd encColumns encBits) (fst encColumns encBits)
  exact mapWith hrow id' id'

theorem program_time (hx : ComputableInPolyTime x enc encVec)
    (hc : ComputableInPolyTime cols enc encColumns) :
    ComputableInPolyTime (fun i => program (x i) (cols i)) enc encInstance := by
  have ha := equations_time hx hc
  have hb := cons' (const 1) hx
  have hz := (ComputableInPolyTime.map (const (encIn := encBits) (encOut := encRat) 0)).comp hc
  exact (listAppend' (listAppend' ha (rat_neg.map.map.comp ha)) (negativeUnits_time.comp hc)).prod
    ((listAppend' (listAppend' hb (rat_neg.map.comp hb)) hz).prod hz)

end Time

section Ordering

variable {m : ℕ} {F : Finset (Label m)}

open RuntimeEllipsoid (label label_injective)

def indices (m : ℕ) : List (Option (Fin m)) := none :: List.ofFn some

def rowOrder (js : List ↥F) : List (Rows F) :=
  (indices m).map (fun i => .inl (i,false)) ++ (indices m).map (fun i => .inl (i,true)) ++
    js.map Sum.inr

theorem rowOrder_nodup {js : List ↥F} (hj : js.Nodup) : (rowOrder js).Nodup := by
  have h : (indices m).Nodup := List.nodup_cons.mpr
    ⟨by simp [List.mem_ofFn], List.nodup_ofFn.mpr (Option.some_injective _)⟩
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨h.map ?_,h.map ?_,?_⟩,
    hj.map Sum.inr_injective,?_⟩
  · intro a b hab; simpa using hab
  · intro a b hab; simpa using hab
  · simp
  · simp

theorem rowOrder_mem {js : List ↥F} (hj : ∀ j, j ∈ js) (i : Rows F) : i ∈ rowOrder js := by
  have h (r : Option (Fin m)) : r ∈ indices m := by cases r <;> simp [indices,List.mem_ofFn]
  rcases i with (⟨r,_|_⟩|j) <;> simp [rowOrder,h,hj]

theorem ordered {L : List (Label m)} (hl : L.Nodup) (he : L.toFinset = F) :
    ∃ js : List ↥F, js.Nodup ∧ (∀ j, j ∈ js) ∧ js.map Subtype.val = L := by
  subst F
  let js := L.attach.map fun t => (⟨t.val,List.mem_toFinset.mpr t.property⟩ : ↥L.toFinset)
  have hm : js.map Subtype.val = L := by
    rw [show js = _ from rfl, List.map_map]
    exact List.attach_map_subtype_val _
  refine ⟨js,List.Nodup.of_map _ (hm.symm ▸ hl),?_,hm⟩
  intro j
  have hj : j.val ∈ js.map Subtype.val := by rw [hm]; exact List.mem_toFinset.mp j.property
  obtain ⟨i,hi,he⟩ := List.mem_map.mp hj
  exact (Subtype.ext he : i = j) ▸ hi

theorem equations_spec (x : QVector m) (js : List ↥F) :
    equations (List.ofFn x) (js.map fun j => label j.val) =
      (indices m).map fun r => js.map fun j => entry r j.val := by
  simp only [equations, indices, List.length_ofFn, Runtime.tabulate_eq, List.map_cons,
    List.map_ofFn, List.map_map, Function.comp_def, label, Runtime.lookup, decide_eq_true_eq]
  rfl

theorem program_spec (x : QVector m) (js : List ↥F) :
    program (List.ofFn x) (js.map fun j => label j.val) =
      table (rowOrder js) js (matrix F) (rhs F x) 0 := by
  have he (u t : ↥F) : label u.val = label t.val ↔ u = t :=
    label_injective.eq_iff.trans Subtype.val_injective.eq_iff
  have hb : 1 :: List.ofFn x = (indices m).map (target x) := by
    rw [indices,List.map_cons,List.map_ofFn]; rfl
  simp only [program,equations_spec,hb,table,rowOrder,List.map_append,List.map_map,
    Function.comp_def,matrix,Sum.elim_inl,Sum.elim_inr,rhs,
    Bool.false_eq_true,ite_false,ite_true,negativeUnits,he,negate]
  rfl

end Ordering
end ThinTrees.RuntimeMarginal
