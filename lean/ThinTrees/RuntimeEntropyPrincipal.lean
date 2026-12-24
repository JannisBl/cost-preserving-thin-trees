module

public import ThinTrees.RuntimeDet
public import ThinTrees.RuntimeEllipsoidEntropy
public import ThinTrees.IntegerOracle

@[expose] public section

/-! # Principal determinants for entropy separation

The input stores the shifted Gram matrix 1 + K, with all left endpoints
followed by all right endpoints. Within each block the order is exactly
that of the integer minimizer. A subset query selects the same positions
in both blocks, and the same selection in rows and columns. -/

namespace ThinTrees.RuntimeEntropy
open RuntimeDet RuntimeSFM
open RuntimeEllipsoid (label)
open Turing.MultiTapeTM ComputableInPolyTime Matrix

def select {α : Type} (l : List α) (w : Word) :=
  ((l.zip w).filter (fun x => x.2)).map Prod.fst

def compress (A : Mat) (w : Word) : Mat :=
  let u := w ++ w
  (select A u).map fun r => select r u

def principal (P : DenseLP.Machine) (A : Mat) (w : Word) :=
  determinant P (compress A w)

section Time
variable {X : Type} {enc : X ↪ List Bool} {A : X → Mat} {w : X → Word}

theorem select_time {α : Type} {e : α ↪ List Bool} {l : X → List α}
    (hl : ComputableInPolyTime l enc (encList e)) (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun x => select (l x) (w x)) enc (encList e) := by
  have hz := (zip e encBool).comp (hl.prod ((bits_encList_polyTime encBool).1.comp hw))
  exact (fst e encBool).map.comp ((ComputableInPolyTime.filter (snd e encBool)).comp hz)

theorem compress_time (ha : ComputableInPolyTime A enc encMat)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun x => compress (A x) (w x)) enc encMat := by
  have hu := bitsAppend hw hw
  exact mapWithInput (f := fun i r => select r (w i ++ w i)) (select_time ha hu)
    (select_time (snd _ _) (hu.comp (fst _ _)))

theorem principal_time (P : DenseLP.Machine) (ha : ComputableInPolyTime A enc encMat)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun x => principal P (A x) (w x)) enc encRat :=
  (determinant_time P).comp (compress_time ha hw)

end Time

section Matrices
variable {ι α : Type}

def entries (l : List ι) (B : Matrix ι ι ℚ) := l.map fun i => l.map (B i)

theorem select_map (l : List ι) (p : ι → Bool) (f : ι → α) :
    select (l.map f) (l.map p) = (l.filter p).map f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : p a <;> simp [select,h] at ih ⊢ <;> exact ih

theorem entries_pack (l : List ι) (B : Matrix ι ι ℚ) :
    entries l B = pack (B.submatrix l.get l.get) := by
  have hh {β : Type} (f : ι → β) : l.map f = List.ofFn (fun i => f (l.get i)) := by
    have h := List.map_ofFn (f := l.get) (g := f)
    rw [List.ofFn_get] at h
    exact h
  rw [entries,hh,RuntimeDet.pack]
  exact congrArg List.ofFn (funext fun i => hh (B (l.get i)))

theorem entries_det [DecidableEq ι] (P : DenseLP.Machine) (B : Matrix ι ι ℚ)
    (hb : (B.map (fun q => (q : ℝ))).PosDef) (s : Finset ι) (l : List ι)
    (hd : l.Nodup) (he : ∀ i, i ∈ l ↔ i ∈ s) :
    determinant P (entries l B) =
      (B.submatrix (fun i : ↥s => i.val) (fun i : ↥s => i.val)).det := by
  have hi : Function.Injective l.get := fun _ _ h => hd.get_inj_iff.mp h
  let u (i : Fin l.length) : ↥s := ⟨l.get i, (he _).mp (List.get_mem _ _)⟩
  have hin : Function.Injective u := fun _ _ h => hi (congrArg Subtype.val h)
  have hq : Function.Surjective u := by
    intro i
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp ((he i.val).mpr i.property)
    exact ⟨j,Subtype.ext hj⟩
  let e := Equiv.ofBijective u ⟨hin,hq⟩
  rw [entries_pack, determinant_eq P _ (show ((B.submatrix l.get l.get).map
      (fun q => (q : ℝ))).PosDef from hb.submatrix hi)]
  exact Matrix.det_submatrix_equiv_self e (B.submatrix Subtype.val Subtype.val)

end Matrices

section Coordinates
variable {E : Type} [Fintype E] [DecidableEq E]

noncomputable def endpoints (E : Type) [Fintype E] : List (E × Bool) :=
  (List.ofFn fun i => ((Fintype.equivFin E).symm i,false)) ++
  (List.ofFn fun i => ((Fintype.equivFin E).symm i,true))

noncomputable def shifted (K : Matrix (E × Bool) (E × Bool) ℚ) :=
  entries (endpoints E) (1 + K)

noncomputable def code (F : Finset E) : Word := label ((EntropySFM.labels E).symm F)

theorem code_eq (F : Finset E) :
    code F = List.ofFn fun i => decide ((Fintype.equivFin E).symm i ∈ F) := by
  rw [code,label]
  refine congrArg List.ofFn (funext fun i => ?_)
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,EntropySFM.labels,Equiv.finsetCongr_symm,
    Equiv.finsetCongr_apply,Finset.mem_map]
  constructor
  · rintro ⟨x,hx,rfl⟩
    simpa using hx
  · exact fun h => ⟨_,h, by simp⟩

theorem endpoints_nodup (E : Type) [Fintype E] : (endpoints E).Nodup := by
  refine List.nodup_append.mpr ⟨List.nodup_ofFn.mpr ?_,List.nodup_ofFn.mpr ?_,?_⟩
  · exact fun _ _ h => (Fintype.equivFin E).symm.injective (congrArg Prod.fst h)
  · exact fun _ _ h => (Fintype.equivFin E).symm.injective (congrArg Prod.fst h)
  · simp [List.mem_ofFn]

omit [DecidableEq E] in
theorem endpoints_mem (i : E × Bool) : i ∈ endpoints E := by
  rcases i with ⟨a,b⟩
  cases b <;> simp [endpoints,List.mem_ofFn] <;> exact (Fintype.equivFin E).symm.surjective a

theorem compress_eq (K : Matrix (E × Bool) (E × Bool) ℚ) (F : Finset E) :
    compress (shifted K) (code F) =
      entries ((endpoints E).filter (fun i => decide (i.1 ∈ F))) (1 + K) := by
  have h : code F ++ code F = (endpoints E).map (fun i => decide (i.1 ∈ F)) := by
    simp only [code_eq,endpoints,List.map_append,List.map_ofFn,Function.comp_def]
  simp only [compress,shifted,entries,h,select_map,List.map_map,Function.comp_def]

theorem principal_eq (P : DenseLP.Machine) (K : Matrix (E × Bool) (E × Bool) ℚ)
    (hk : (Optimization.realMatrix K).PosSemidef) (F : Finset E) :
    principal P (shifted K) (code F) = Optimization.principal K F := by
  have hc : (1 + K).map (fun q => (q : ℝ)) = 1 + Optimization.realMatrix K := by
    ext i j
    simp [Optimization.realMatrix,Matrix.one_apply]
    split <;> simp
  have hp : ((1 + K).map (fun q => (q : ℝ))).PosDef :=
    hc.symm ▸ Matrix.PosDef.one.add_posSemidef hk
  rw [principal,compress_eq]
  exact entries_det P (1+K) hp (F ×ˢ Finset.univ) _ ((endpoints_nodup E).filter _)
    (fun i => by simp [endpoints_mem])

end Coordinates
end ThinTrees.RuntimeEntropy
