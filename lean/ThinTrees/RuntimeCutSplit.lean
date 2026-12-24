module

public import ThinTrees.RuntimeCutSearch

@[expose] public section

/-! # Restriction and contraction in the binary representation

Number vertices by counting smaller vertices with the same membership
bit. In the right child reserve zero for the contracted set. All edge
labels survive both calls, with zero mass on the unused labels.
-/

namespace ThinTrees.Runtime.TightSearch
open Turing.MultiTapeTM ComputableInPolyTime
open CostLP Decomposition Finset Marginal

def before (s : List Bool) (j : ℕ) :=
  ((List.range s.length).map fun i =>
    if s.getD i false && decide (i < j) then 1 else 0).sum

def other (s : List Bool) := s.map (!·)
def left (s : List Bool) (j : ℕ) :=
  if s.getD j false then before s j else 0
def right (s : List Bool) (j : ℕ) :=
  if s.getD j false then 0 else before (other s) j + 1

def child (b : Bool) (z : Point) (s : List Bool) : Point :=
  let n := if b then pop s else pop (other s) + 1
  let f := if b then left else right
  let g := z.1.2.map fun e => (f s e.1,f s e.2)
  let w := (List.range z.2.length).map (fun i =>
    if internal z.1.2 s i = b then z.2.getD i 0 else 0)
  ((n,g),w)

def edges (z : Point) (s : List Bool) :=
  (List.range z.2.length).map (internal z.1.2 s)

def zeros (z : Point) := z.2.map (fun q => decide (q = 0))

section Time
variable {α : Type} {ei : α ↪ List Bool} {s : α → List Bool} {j : α → ℕ}

theorem before_time (hs : ComputableInPolyTime s ei encBits)
    (hj : ComputableInPolyTime j ei encNat) :
    ComputableInPolyTime (fun a => before (s a) (j a)) ei encNat := by
  have hx := fst ei encUnary
  have hi := snd ei encUnary
  have h := bool_and' (bitsGetDWithInput (hs.comp hx) hi false)
    (binary_lt' (unary_to_binary.comp hi) (hj.comp hx))
  unfold before
  refine binary_sum.comp ?_
  apply listTabulate (length_bits.comp hs)
  exact h.ite (const 1) (const 0)

theorem other_time : ComputableInPolyTime other encBits encBits :=
  bitsMapWithInput (f := fun _ b => !b) id' (bool_not.comp (snd encBits encBool))

theorem vertex_time (b : Bool) (hs : ComputableInPolyTime s ei encBits)
    (hj : ComputableInPolyTime j ei encNat) :
    ComputableInPolyTime (fun a => (if b then left else right) (s a) (j a)) ei encNat := by
  have h := listGetD_binary (encA := encBool) false hs hj
  cases b
  · exact h.ite (const 0) (binary_add' (before_time (other_time.comp hs) hj) (const 1))
  · exact h.ite (before_time hs hj) (const 0)

abbrev encPair := encProd encPoint encBits
abbrev encEdge := encProd encNat encNat

theorem child_time (b : Bool) :
    ComputableInPolyTime (fun p : Point × List Bool => child b p.1 p.2) encPair encPoint := by
  have hx := fst encPoint encBits
  have hm := snd encPoint encBits
  have hme := hm.comp (fst encPair encEdge)
  have he := snd encPair encEdge
  have hp := fst encPair encUnary
  have hi := snd encPair encUnary
  have hkeep := (internal_time (hx.fst'.snd'.comp hp) (hm.comp hp) hi).decide_eq' (const b)
  have hw := listGetDWithInput (hx.snd'.comp hp) hi 0
  unfold child
  dsimp only
  refine ComputableInPolyTime.prod (ComputableInPolyTime.prod ?_ ?_) ?_
  · cases b
    · exact binary_add' (pop_time.comp (other_time.comp hm)) (const 1)
    · exact pop_time.comp hm
  · apply mapWithInput hx.fst'.snd'
    exact (vertex_time b hme he.fst').prod (vertex_time b hme he.snd')
  · apply listTabulate hx.snd'.length_list'
    exact ite_decide hkeep hw (const 0)

theorem edges_time :
    ComputableInPolyTime (fun p : Point × List Bool => edges p.1 p.2) encPair encBits := by
  have hx := fst encPoint encBits
  have hp := fst encPair encUnary
  unfold edges
  apply mapToBitsWithInput (unary_range' hx.snd'.length_list')
  exact internal_time (hx.fst'.snd'.comp hp) ((snd encPoint encBits).comp hp)
    (snd encPair encUnary)

theorem zeros_time : ComputableInPolyTime zeros encPoint encBits :=
  listToBits.comp ((ComputableInPolyTime.map (rat_eq' id' (const 0))).comp
    (snd encGraphData (encList encRat)))

end Time

variable {n m : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty)

lemma other_mask : other (maskOf S) = maskOf Sᶜ := by
  simp [other,maskOf,List.map_ofFn,Function.comp_def]

lemma before_card (j : Fin n) :
    before (maskOf S) j.val = (S.filter (fun i => i < j)).card := by
  simp only [before,mask_length,tabulate_eq,List.sum_ofFn,mask_lookup,Bool.and_eq_true,
    decide_eq_true_eq,sum_boole,Nat.cast_id]
  congr 1
  ext
  simp

lemma before_index (j : Fin n) (hj : j ∈ S) :
    before (maskOf S) j.val = ((S.orderIsoOfFin rfl).symm ⟨j,hj⟩).val := by
  let e := (S.orderIsoOfFin rfl).symm
  rw [before_card,← Fin.card_Iio]
  refine card_bij' (fun i hi => e ⟨i,(mem_filter.mp hi).1⟩)
    (fun k _ => (e.symm k).val) ?_ ?_ ?_ ?_
  · intro i hi
    exact mem_Iio.mpr (e.strictMono (show (⟨i,(mem_filter.mp hi).1⟩ : S) < ⟨j,hj⟩ from
      (mem_filter.mp hi).2))
  · intro k hk
    have hh : e.symm k < (⟨j,hj⟩ : S) := by
      apply e.lt_iff_lt.mp
      rw [e.apply_symm_apply]
      exact mem_Iio.mp hk
    exact mem_filter.mpr ⟨(e.symm k).property,hh⟩
  · intro i hi
    simp
  · intro k hk
    exact e.apply_symm_apply _

lemma left_eq (j : Fin n) : left (maskOf S) j.val = ((numbering S hS).left j).val := by
  by_cases hj : j ∈ S
  · simp only [left,mask_lookup,decide_eq_true_eq,hj,ite_true,numbering,dite_true]
    exact before_index S j hj
  have he : S.filter (fun i => i < S.min' hS) = ∅ := by
    ext i
    simp only [mem_filter,notMem_empty,iff_false]
    exact fun h => (not_lt_of_ge (min'_le S i h.1)) h.2
  simp only [left,mask_lookup,decide_eq_true_eq,hj,ite_false,numbering,dite_false]
  rw [← before_index S _ (min'_mem S hS),before_card,he,card_empty]

lemma right_eq (j : Fin n) : right (maskOf S) j.val = ((numbering S hS).right j).val := by
  by_cases hj : j ∈ S
  · simp only [right,mask_lookup,decide_eq_true_eq,numbering,hj,ite_true,mem_compl,not_true,dite_false]; rfl
  have hh := before_index Sᶜ j (mem_compl.mpr hj)
  simp only [right,mask_lookup,decide_eq_true_eq,hj,ite_false,numbering,other_mask,hh,
    dite_eq_left (mem_compl.mpr hj),Fin.val_succ]

variable (G : Graph n m) (x : QVector m)

lemma zeros_point : zeros (point G x) = maskOf (univ.filter fun e => x e = 0) := by
  simp [zeros,point,maskOf,List.map_ofFn,Function.comp_def]

lemma edges_point : edges (point G x) (maskOf S) = maskOf (G.inside S) := by
  simp only [edges,point,List.length_ofFn,tabulate_eq,maskOf]
  apply congrArg List.ofFn
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  exact internal_mask G S i

lemma child_left :
    child true (point G x) (maskOf S) =
      point (quotient G (numbering S hS).left) (CostLP.restrict (G.inside S) x) := by
  simp only [child,ite_true,point,graph,quotient,Function.comp_def,List.map_ofFn,
    pop_mask,left_eq S hS,List.length_ofFn,tabulate_eq,lookup]
  congr 2
  funext i
  exact if_congr (internal_mask G S i) rfl rfl

lemma child_right :
    child false (point G x) (maskOf S) =
      point (quotient G (numbering S hS).right) (CostLP.restrict (G.inside S)ᶜ x) := by
  simp only [child,Bool.false_eq_true,ite_false,point,graph,quotient,Function.comp_def,
    List.map_ofFn,other_mask,pop_mask,right_eq S hS,List.length_ofFn,tabulate_eq,
    lookup]
  congr 2
  funext i
  unfold CostLP.restrict
  refine if_congr ?_ rfl rfl
  rw [mem_compl,← internal_mask G S i]
  simp [graph]

end ThinTrees.Runtime.TightSearch
