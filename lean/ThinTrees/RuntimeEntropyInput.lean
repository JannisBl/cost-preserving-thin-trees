module

public import ThinTrees.RuntimeEntropyTangent

@[expose] public section

/-! # Reading bin data from a rational ellipsoid center

Each bin records positions of its two methods of indexing a matrix
entry, and the score positions. The two positions coincide exactly on
the diagonal, where decoding sets the value without reading the center.
Fixed scores are zero in the integer and tangent computations.
-/

namespace ThinTrees.RuntimeEntropy
open RuntimeDet RuntimeSFM DenseLP.Binary
open Turing.MultiTapeTM ComputableInPolyTime
open Midpoint.Program Threshold

abbrev Fields := List (List (ℕ × ℕ)) × List ℕ
abbrev encPair := encProd encUnary encUnary
abbrev encFields := encProd (encList (encList encPair)) (encList encUnary)

def entry (d : ℚ) (x : List ℚ) (k : ℕ × ℕ) : ℚ :=
  if k.1 == k.2 then d else (x.getD k.1 0 + x.getD k.2 0) / 2

def matrix (d : ℚ) (x : List ℚ) (f : Fields) : Mat :=
  f.1.map fun row => row.map (entry d x)

def scores (u : Word) (x : List ℚ) (f : Fields) :=
  (f.2.zip u).map fun p => if p.2 then x.getD p.1 0 else 0

def read (u : Word) (x : List ℚ) (f : Fields) : Bin Fields :=
  (f,matrix 2 x f,scores u x f)

def inputs (u : Word) (x : List ℚ) (fs : List Fields) := fs.map (read u x)

def evaluate (P : DenseLP.Machine) (u : Word) (x : List ℚ) (p : Fields × Word)
    (y : List ℚ) : ℚ :=
  tangent P (matrix 2 x p.1) (scores u x p.1) u p.2 (matrix 1 y p.1) (scores u y p.1)

section Time
variable {X : Type} {enc : X ↪ List Bool} {x y : X → List ℚ} {f : X → Fields}
    {fs : X → List Fields} {u : X → Word} {p : X → Fields × Word}

theorem matrix_time (d : ℚ) (hx : ComputableInPolyTime x enc encVec)
    (hf : ComputableInPolyTime f enc encFields) :
    ComputableInPolyTime (fun i => matrix d (x i) (f i)) enc encMat := by
  let e := encProd enc (encList encPair)
  have hv := (hx.comp (fst enc (encList encPair))).comp (fst e encPair)
  have hk := snd e encPair
  refine mapWithInput (f := fun i row => row.map (entry d (x i))) hf.fst' ?_
  refine mapWithInput (f := fun i => entry d (x i.1)) (snd enc (encList encPair)) ?_
  exact (unary_beq hk.fst' hk.snd').ite (const d)
    (rat_div' (rat_add' (listGetDWithInput hv hk.fst' 0) (listGetDWithInput hv hk.snd' 0))
      (const 2))

theorem scores_time (hu : ComputableInPolyTime u enc encBits)
    (hx : ComputableInPolyTime x enc encVec) (hf : ComputableInPolyTime f enc encFields) :
    ComputableInPolyTime (fun i => scores (u i) (x i) (f i)) enc encVec := by
  have hl := (zip encUnary encBool).comp
    (hf.snd'.prod ((bits_encList_polyTime encBool).1.comp hu))
  have hk := snd enc (encProd encUnary encBool)
  refine mapWithInput (f := fun i k => if k.2 then (x i).getD k.1 0 else 0) hl ?_
  exact hk.snd'.ite (listGetDWithInput (hx.comp (fst _ _)) hk.fst' 0) (const 0)

theorem inputs_time (hu : ComputableInPolyTime u enc encBits)
    (hx : ComputableInPolyTime x enc encVec) (hf : ComputableInPolyTime fs enc (encList encFields)) :
    ComputableInPolyTime (fun i => inputs (u i) (x i) (fs i)) enc (encList (encBin encFields)) := by
  have hp := fst enc encFields
  have hq := snd enc encFields
  exact mapWithInput (f := fun i => read (u i) (x i)) hf (hq.prod
    ((matrix_time 2 (hx.comp hp) hq).prod (scores_time (hu.comp hp) (hx.comp hp) hq)))

theorem evaluate_time (P : DenseLP.Machine) (hu : ComputableInPolyTime u enc encBits)
    (hx : ComputableInPolyTime x enc encVec)
    (hp : ComputableInPolyTime p enc (encProd encFields encBits))
    (hy : ComputableInPolyTime y enc encVec) :
    ComputableInPolyTime (fun i => evaluate P (u i) (x i) (p i) (y i)) enc encRat :=
  tangent_time P (matrix_time 2 hx hp.fst') (scores_time hu hx hp.fst') hu hp.snd'
    (matrix_time 1 hy hp.fst') (scores_time hu hy hp.fst')

end Time

section Correctness
open RuntimeEllipsoid (vector)
variable {E G D : Type} [Fintype E] [DecidableEq E] [Fintype G] [Fintype D]
  (e : Fin (Fintype.card (Chart.K E G D)) ≃ Chart.K E G D)

noncomputable def fields (j : D) : Fields :=
  ((endpoints E).map fun i => (endpoints E).map fun k =>
      ((e.symm (Chart.Kidx j i k)).val,(e.symm (Chart.Kidx j k i)).val),
    List.ofFn fun i => (e.symm (.inr (.inr (.inr (j,.inr ((Fintype.equivFin E).symm i)))))).val)

theorem entry_eq (d : ℚ) (x : Chart.K E G D → ℚ) (j : D) (i k : E × Bool) :
    entry d (vector e x) ((e.symm (Chart.Kidx j i k)).val,(e.symm (Chart.Kidx j k i)).val) =
      if i = k then d else (x (Chart.Kidx j i k) + x (Chart.Kidx j k i)) / 2 := by
  have he : ((e.symm (Chart.Kidx j i k)).val == (e.symm (Chart.Kidx j k i)).val) =
      true ↔ i = k := by
    rw [beq_iff_eq,Fin.val_inj,e.symm.apply_eq_iff_eq]
    simp [Chart.Kidx,eq_comm]
  simp only [entry,he,vector,Runtime.lookup,Equiv.apply_symm_apply]

theorem matrix_eq (x : Chart.K E G D → ℚ) (j : D) :
    matrix 1 (vector e x) (fields e j) = unshifted (Entropy.kernel x j) := by
  simp only [matrix,fields,List.map_map,Function.comp_def,entry_eq,unshifted,entries,
    Entropy.kernel,Chart.project]
  rfl

theorem shifted_eq (x : Chart.K E G D → ℚ) (j : D) :
    matrix 2 (vector e x) (fields e j) = shifted (Entropy.kernel x j) := by
  simp only [matrix,fields,List.map_map,Function.comp_def,entry_eq,shifted,entries,
    Entropy.kernel,Chart.project]
  refine List.map_congr_left (fun i _ => List.map_congr_left fun k _ => ?_)
  by_cases h : i = k <;> norm_num [h,Matrix.one_apply]

theorem scores_eq (U : Finset E) (x : Chart.K E G D → ℚ) (j : D) :
    scores (code U) (vector e x) (fields e j) = data (Entropy.score U x j) := by
  simp only [scores,fields,code_eq,RuntimeEllipsoid.zip_fn,List.map_ofFn,Function.comp_def,
    vector,Runtime.lookup,Equiv.apply_symm_apply,decide_eq_true_eq,data,Entropy.score]

theorem inputs_eq (U : Finset E) (x : Chart.K E G D → ℚ) (js : List D) :
    inputs (code U) (vector e x) (js.map (fields e)) =
      bins (fields e) (Entropy.kernel x) (Entropy.score U x) js := by
  simp only [inputs,List.map_map,Function.comp_def,read,shifted_eq,scores_eq,bins]

theorem evaluate_eq (P : DenseLP.Machine) (R : Midpoint.Program (E × Bool) E G D) {σ : E → ℝ}
    (hd : R.Data σ) (U : Finset E) (x : Chart.K E G D → ℚ)
    (hx : R.Explicit σ U (Chart.decode R σ U (Chart.cast x))) (p : D × Finset E)
    (y : Chart.K E G D → ℚ) :
    evaluate P (code U) (vector e x) (report (fields e) p) (vector e y) =
      Entropy.tangent R U x p.1 p.2 y := by
  simp only [evaluate,report,shifted_eq,matrix_eq,scores_eq,tangent_eq P R hd U x hx]

end Correctness
end ThinTrees.RuntimeEntropy
