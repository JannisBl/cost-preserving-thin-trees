module

public import ThinTrees.RuntimePSDMath
public import ThinTrees.RuntimeAugment

@[expose] public section

/-! # A binary symmetric elimination routine

The state consists of one pivot mask and the remaining order. A negative
pivot or a nonzero off-diagonal in a zero pivot row freezes this state.
After the last tick the machine back-substitutes a witness, if needed. -/

namespace ThinTrees.RuntimePSD
open ThinTrees.Runtime RuntimeDet Optimization.Symmetric Matrix
open Turing.MultiTapeTM DenseLP.Binary

abbrev State := List Bool × List ℕ
abbrev encOrder := encList encUnary
abbrev encState := encProd encBits encOrder
abbrev encInput := encProd encMat encOrder

def coeff (A : Mat) (s : List Bool) : Mat :=
  (List.range A.length).map fun i =>
    if s.getD i false then A.getD i [] else unitVec A.length i

def rhs (s : List Bool) (v : List ℚ) :=
  (List.range v.length).map fun j => if s.getD j false then 0 else v.getD j 0

variable (P : DenseLP.Machine)

def reconstruct (A : Mat) (s : List Bool) (v : List ℚ) :=
  linear P (coeff A s) (rhs s v)

def entry (A : Mat) (s : List Bool) (i j : ℕ) : ℚ :=
  RuntimeEllipsoid.dot (A.getD i []) (reconstruct P A s (unitVec A.length j))

def hits (A : Mat) (s : List Bool) (i : ℕ) (l : List ℕ) :=
  l.filter fun j => decide (entry P A s i j ≠ 0)

def step (A : Mat) (q : State) : State :=
  let i := q.2.headD 0
  let a := entry P A q.1 i i
  if q.2.isEmpty then q else
  if a < 0 then q else
  if a = 0 then if (hits P A q.1 i q.2.tail).isEmpty then (q.1,q.2.tail) else q
  else (Augmentation.proposal q.1 i,q.2.tail)

def off (n i j : ℕ) (r : ℚ) : List ℚ :=
  (List.range n).map fun k =>
    (if k == j then 1 else 0) - r * (if k == i then 1 else 0)

def read (A : Mat) (q : State) : Mat :=
  let i := q.2.headD 0
  let j := (hits P A q.1 i q.2.tail).headD 0
  let r := (entry P A q.1 j j + 1) / (2 * entry P A q.1 i j)
  if q.2.isEmpty then [] else
    [reconstruct P A q.1
      (if entry P A q.1 i i < 0 then unitVec A.length i else off A.length i j r)]

def run (a : Mat × List ℕ) :=
  read P a.1 ((step P a.1)^[a.2.length] (List.replicate a.1.length false,a.2))

variable {n : ℕ} {A B : Square n} {s : Finset (Fin n)}

lemma unit_eq (i : Fin n) : unitVec n i.val = List.ofFn (basis i) := by
  rw [unitVec,tabulate_eq]
  apply congrArg List.ofFn
  ext j
  simp [basis,Pi.single_apply,Fin.val_inj]

lemma coeff_eq (A : Square n) (s : Finset (Fin n)) :
    coeff (pack A) (maskOf s) = pack (system A s) := by
  simp only [coeff,pack,List.length_ofFn,tabulate_eq,mask_lookup,decide_eq_true_eq,lookup,unit_eq]
  apply congrArg List.ofFn
  ext i : 1
  by_cases h : i ∈ s <;> simp [h] <;> ext j <;> simp [system,basis,h,Pi.single_apply]

lemma rhs_eq (s : Finset (Fin n)) (w : Vec n) :
    rhs (maskOf s) (List.ofFn w) = List.ofFn (clearAt s w) := by
  simp only [rhs,List.length_ofFn,tabulate_eq,mask_lookup,decide_eq_true_eq,lookup]
  rfl

lemma reconstruct_eq (h : Stage A s B) (w : Vec n) :
    reconstruct P (pack A) (maskOf s) (List.ofFn w) = List.ofFn (back A s w) := by
  rw [reconstruct,coeff_eq,rhs_eq,linear_eq _ _ _ h.regular]
  rfl

lemma entry_eq (h : Stage A s B) (i j : Fin n) :
    entry P (pack A) (maskOf s) i.val j.val = B i j := by
  rw [entry,show (pack A).length = n by simp [pack],unit_eq,reconstruct_eq P h]
  have hl : (pack A).getD i.val [] = List.ofFn (A i) := lookup _ _ _
  rw [hl,RuntimeEllipsoid.dot,RuntimeEllipsoid.zip_fn,List.map_ofFn,List.sum_ofFn]
  change (A *ᵥ back A s (basis j)) i = _
  rw [h.residual,basis,mulVec_single_one]
  rfl

lemma hits_eq (h : Stage A s B) (i : Fin n) (l : List (Fin n)) :
    (hits P (pack A) (maskOf s) i.val (l.map Fin.val)).head? =
      (l.find? (fun j => decide (B i j ≠ 0))).map Fin.val := by
  simp only [hits,List.head?_filter,List.find?_map,Function.comp_def,entry_eq P h]

lemma off_eq (B : Square n) (i j : Fin n) :
    off n i.val j.val ((B j j + 1) / (2 * B i j)) = List.ofFn (offDiagonal B i j) := by
  rw [off,tabulate_eq]
  apply congrArg List.ofFn
  ext k
  simp [offDiagonal,basis,Pi.single_apply,Fin.val_inj]

end ThinTrees.RuntimePSD
