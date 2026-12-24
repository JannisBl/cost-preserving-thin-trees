module

public import ThinTrees.RuntimeEllipsoidCollect
public import ThinTrees.IntegerSFM

@[expose] public section

/-! # Bit-string implementation of the submodular probe

Sort the integer indices of the coordinates in descending order. The
value list is evaluated once in prefix order. Consecutive differences
give the Lovász gradient, and the first minimum gives the candidate.
-/

namespace ThinTrees.RuntimeSFM
open RuntimeEllipsoid MoveSearch

abbrev Word := List Bool
abbrev Value := Word → ℤ
abbrev Entry := Word × ℤ

abbrev earlier (x : Vec) (i j : ℕ) := x.getD j 0 ≤ x.getD i 0

def sorted (x : Vec) := (List.range x.length).insertionSort (earlier x)

def mask (n : ℕ) (l : List ℕ) : Word :=
  (List.range n).map fun j => decide (j ∈ l)

def masks (n : ℕ) (l : List ℕ) : Labels :=
  (List.range (l.length + 1)).map fun t => mask n (l.take t)

def values (f : Value) (A : Labels) : List Entry := A.map fun v => (v, f v)

def prefer (x y : Entry) : Entry := if x.2 ≤ y.2 then x else y

def best (z : Entry) (A : List Entry) : Entry := A.foldr prefer z

def delta (j : ℕ) (l : List ℕ) (A : List Entry) : ℤ :=
  ((l.zip (A.zip A.tail)).map fun q =>
    if q.1 == j then q.2.2.2 - q.2.1.2 else 0).sum

def greedy (f : Value) (n : ℕ) (l : List ℕ) : Word × Vec :=
  let A := values f (masks n l)
  ((best (A.reverse.headD ([], 0)) A).1, (List.range n).map fun j => (delta j l A : ℚ))

def outside (x : Vec) (i : ℕ) : Bool :=
  decide (x.getD i 0 < 0) || decide (1 < x.getD i 0)

def axis (x : Vec) (i : ℕ) : Vec :=
  (List.range x.length).map fun j =>
    if j == i then (if x.getD i 0 < 0 then -1 else 1) else 0

def probe (f : Value) (x : Vec) : Word × Vec :=
  let l := (List.range x.length).filter (outside x)
  if l.isEmpty then greedy f x.length (sorted x)
  else (List.replicate x.length false, axis x (l.headD 0))

section Correctness
variable {m : ℕ} {f : Value} {g : Subsets m → ℤ}
    (h : ∀ T, f (label T) = g T)

theorem getD_ofFn (x : Fin m → ℚ) (i : Fin m) :
    (List.ofFn x).getD i.val 0 = x i := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

theorem sorted_spec (x : Fin m → ℚ) :
    sorted (List.ofFn x) = (Lovasz.order x).map Fin.val := by
  rw [Lovasz.order, List.map_insertionSort _ (earlier (List.ofFn x)) _ _ ?_]
  · have hh : (List.finRange m).map Fin.val = List.range m := by
      rw [← List.ofFn_eq_map]
      simpa using (range_fn m id).symm
    rw [sorted, List.length_ofFn, hh]
  intro i _ j _
  simp only [earlier,Lovasz.earlier,getD_ofFn]

theorem mask_spec (l : List (Fin m)) :
    mask m (l.map Fin.val) = label l.toFinset := by
  rw [mask, range_fn, label]
  refine congrArg List.ofFn (funext fun i => ?_)
  simp [List.mem_map,Fin.val_inj]

private theorem prefix_formula (A : Subsets m) (l : List (Fin m)) :
    Lovasz.prefixes A l =
      (List.range (l.length+1)).map fun t => A ∪ (l.take t).toFinset := by
  induction l generalizing A with
  | nil => simp [Lovasz.prefixes]
  | cons a l ih =>
    rw [Lovasz.prefixes, ih, List.length_cons, List.range_succ_eq_map (n := l.length + 1), List.map_cons,
      List.map_map]
    simp only [List.take_zero,List.toFinset_nil,Finset.union_empty,Function.comp_def,
      Nat.succ_eq_add_one,List.take_succ_cons,List.toFinset_cons]
    congr 1
    apply List.map_congr_left
    intro t _
    ext i
    simp only [Finset.mem_union, Finset.mem_insert]
    tauto

theorem masks_spec (l : List (Fin m)) :
    masks m (l.map Fin.val) = (Lovasz.prefixes ∅ l).map label := by
  rw [masks,List.length_map,prefix_formula,List.map_map]
  apply List.map_congr_left
  intro t _
  rw [← List.map_take,mask_spec,Function.comp_apply,Finset.empty_union]

def chain (g : Subsets m → ℤ) (A : Subsets m) (l : List (Fin m)) :=
  (Lovasz.prefixes A l).map fun T => (label T,g T)

theorem values_spec (l : List (Fin m)) (h : ∀ T, f (label T) = g T) :
    values f (masks m (l.map Fin.val)) = chain g ∅ l := by
  simp only [values,masks_spec,List.map_map,Function.comp_def,h,chain]

theorem chain_cons (A : Subsets m) (i : Fin m) (l : List (Fin m)) :
    chain g A (i :: l) = (label A, g A) :: chain g (insert i A) l := by
  simp only [chain,Lovasz.prefixes,List.map_cons]

theorem chain_last (g : Subsets m → ℤ) (A : Subsets m) (l : List (Fin m)) :
    let U := A ∪ l.toFinset
    (chain g A l).reverse.head? = some (label U,g U) := by
  induction l generalizing A with
  | nil => simp [chain,Lovasz.prefixes]
  | cons i l ih =>
    have hu : A ∪ (i :: l).toFinset = insert i A ∪ l.toFinset := by
      ext j
      simp only [Finset.mem_union,List.toFinset_cons,Finset.mem_insert]
      tauto
    simp only [hu, chain_cons, List.reverse_cons, List.head?_append, ih]
    rfl

theorem chain_best (g : Subsets m → ℤ) (A : Subsets m) (l : List (Fin m)) :
    let U := A ∪ l.toFinset
    let q := Lovasz.answer g A l
    best (label U, g U) (chain g A l) = (label q.T, q.val) := by
  induction l generalizing A with
  | nil => simp [best,chain,Lovasz.prefixes,prefer,Lovasz.answer,Lovasz.scan,Plan.run]
  | cons i l ih =>
    have hu : A ∪ (i :: l).toFinset = insert i A ∪ l.toFinset := by
      ext j
      simp only [Finset.mem_union,List.toFinset_cons,Finset.mem_insert]
      tauto
    dsimp only at ih ⊢
    simp only [hu, chain_cons, Lovasz.answer_cons, best, List.foldr_cons] at ih ⊢
    rw [ih]
    simp only [prefer, Lovasz.combine]
    split
    · rw [min_eq_left ‹_›]
    · rw [min_eq_right (le_of_not_ge ‹_›)]

theorem chain_delta (g : Subsets m → ℤ) (A : Subsets m) (l : List (Fin m)) (j : Fin m) :
    delta j.val (l.map Fin.val) (chain g A l) = (Lovasz.answer g A l).d j := by
  induction l generalizing A with
  | nil => simp [delta,Lovasz.answer,Lovasz.scan,Plan.run]
  | cons i l ih =>
    have hc : chain g (insert i A) l =
        (label (insert i A),g (insert i A)) :: (chain g (insert i A) l).tail := by
      cases l <;> simp [chain,Lovasz.prefixes]
    rw [chain_cons,Lovasz.answer_cons]
    specialize ih (insert i A)
    simp only [Lovasz.combine, ← ih, delta, List.map_cons, List.tail_cons]
    generalize he : chain g (insert i A) l = u at hc ⊢
    cases u with
    | nil => cases hc
    | cons y ys =>
      have hy := (List.cons.inj hc).1
      simp only [hy,List.tail_cons,List.zip_cons_cons,List.map_cons,List.sum_cons,
        beq_iff_eq,Fin.val_inj]
      rw [add_comm]

include h in
theorem greedy_spec (l : List (Fin m)) :
    let q := Lovasz.answer g ∅ l
    greedy f m (l.map Fin.val) =
      (label q.T,List.ofFn fun j => (q.d j : ℚ)) := by
  have hb := chain_best g ∅ l
  simp only [Finset.empty_union] at hb
  simp only [greedy, values_spec l h, List.headD_eq_head?, chain_last, Finset.empty_union,
    Option.getD_some, hb, range_fn, chain_delta]

theorem outside_spec (x : Fin m → ℚ) (i : Fin m) :
    outside (List.ofFn x) i.val = true ↔ i ∈ SFM.bad x := by
  simp [outside,SFM.bad]

theorem first_bad (x : Fin m → ℚ) (hx : (SFM.bad x).Nonempty) :
    (List.range m).find? (outside (List.ofFn x)) = some ((SFM.bad x).min' hx).val := by
  let i := (SFM.bad x).min' hx
  refine List.find?_range_eq_some.mpr ⟨(outside_spec x i).mpr (Finset.min'_mem _ _),
    List.mem_range.mpr i.isLt, ?_⟩
  intro j hj
  let k : Fin m := ⟨j,lt_trans hj i.isLt⟩
  have hnot : k ∉ SFM.bad x := fun hk => Nat.not_le_of_gt hj (Finset.min'_le _ k hk)
  simpa only [Bool.not_eq_true', ← Bool.not_eq_true] using mt (outside_spec x k).mp hnot

theorem axis_spec (x : Fin m → ℚ) (i : Fin m) :
    axis (List.ofFn x) i.val = List.ofFn (SFM.axis x i) := by
  simp only [axis,List.length_ofFn,range_fn,beq_iff_eq,Fin.val_inj,getD_ofFn]
  rfl

include h in
theorem probe_spec (x : Fin m → ℚ) :
    let r := (SFM.probe x).run g
    probe f (List.ofFn x) = (label r.1,List.ofFn r.2) := by
  simp only [probe,List.length_ofFn,SFM.probe]
  let l := (List.range m).filter (outside (List.ofFn x))
  by_cases hx : (SFM.bad x).Nonempty
  · have hhead : l.head? = some ((SFM.bad x).min' hx).val := by
      unfold l
      rw [List.head?_filter, first_bad _ hx]
    have hn : l.isEmpty = false := by
      generalize l = yy at hhead ⊢
      cases yy <;> simp_all
    have hd : l.headD 0 = ((SFM.bad x).min' hx).val := by
      rw [List.headD_eq_head?,hhead]; rfl
    have he : label (∅ : Subsets m) = List.replicate m false := by
      simp [label,List.ofFn_const]
    unfold l at hn hd
    simp only [dite_eq_left hx,Plan.run,hn,hd,axis_spec,he,Bool.false_eq_true,↓reduceIte]
  · have hl : l = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro j hj
      obtain ⟨hm,hb⟩ := List.mem_filter.mp hj
      exact hx ⟨_, (outside_spec x ⟨j,List.mem_range.mp hm⟩).mp hb⟩
    unfold l at hl
    have hg := greedy_spec h (Lovasz.order x)
    simp only [dite_eq_right hx,Plan.run_bind,Plan.run,hl,List.isEmpty_nil,↓reduceIte,sorted_spec]
    simpa only [Lovasz.separate,Lovasz.answer,Plan.run] using hg

end Correctness
end ThinTrees.RuntimeSFM
