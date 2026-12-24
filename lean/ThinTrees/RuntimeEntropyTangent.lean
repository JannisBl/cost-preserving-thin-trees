module

public import ThinTrees.RuntimeEntropy

@[expose] public section

/-! # The entropy tangent at a rational center

The columns of the inverse are obtained by solving linear systems.
Pairing those columns with rows of a test matrix gives the trace term.
The paired endpoint order is related to the compressed matrix by a
simultaneous permutation of rows and columns. -/

namespace ThinTrees.RuntimeEntropy
open RuntimeDet RuntimeSFM DenseLP.Binary Matrix
open Turing.MultiTapeTM ComputableInPolyTime

variable (P : DenseLP.Machine)

def traceTerm (A B : Mat) : ℚ :=
  (((inverseCols P A).zip B).map fun r => RuntimeEllipsoid.dot r.1 r.2).sum

def products (z y : List ℚ) (u w : Word) : ℚ :=
  ((List.range z.length).map fun i =>
    if w.getD i false && u.getD i false then z.getD i 0 * y.getD i 0 else 0).sum

def tangent (A : Mat) (z : List ℚ) (u w : Word) (B : Mat) (y : List ℚ) : ℚ :=
  16 * traceTerm P (compress A w) (compress B w) - 2 * products z y u w

section Time
variable {X : Type} {enc : X ↪ List Bool} {A B : X → Mat}
  {z y : X → List ℚ} {u w : X → Word}

theorem traceTerm_time (ha : ComputableInPolyTime A enc encMat)
    (hb : ComputableInPolyTime B enc encMat) :
    ComputableInPolyTime (fun x => traceTerm P (A x) (B x)) enc encRat := by
  have hz := (zip encVec encVec).comp (((inverseCols_time P).comp ha).prod hb)
  exact rat_sum.comp ((RuntimeEllipsoid.dot_time (fst encVec encVec)
    (snd encVec encVec)).map.comp hz)

theorem products_time (hz : ComputableInPolyTime z enc encVec)
    (hy : ComputableInPolyTime y enc encVec) (hu : ComputableInPolyTime u enc encBits)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun x => products (z x) (y x) (u x) (w x)) enc encRat := by
  have hp := fst enc encUnary
  have hi := snd enc encUnary
  have hf := bool_and' (bitsGetDWithInput (hw.comp hp) hi false)
    (bitsGetDWithInput (hu.comp hp) hi false)
  unfold products
  refine rat_sum.comp ?_
  apply listTabulate (length_list' hz)
  exact hf.ite (rat_mul' (listGetDWithInput (hz.comp hp) hi 0)
    (listGetDWithInput (hy.comp hp) hi 0)) (const 0)

theorem tangent_time (ha : ComputableInPolyTime A enc encMat)
    (hz : ComputableInPolyTime z enc encVec) (hu : ComputableInPolyTime u enc encBits)
    (hw : ComputableInPolyTime w enc encBits) (hb : ComputableInPolyTime B enc encMat)
    (hy : ComputableInPolyTime y enc encVec) :
    ComputableInPolyTime (fun x => tangent P (A x) (z x) (u x) (w x) (B x) (y x)) enc encRat :=
  rat_sub' (rat_mul' (const 16)
    (traceTerm_time P (compress_time ha hw) (compress_time hb hw)))
    (rat_mul' (const 2) (products_time hz hy hu hw))

end Time

theorem traceTerm_eq {n : ℕ} (A B : RuntimeDet.Square n) (ha : A.det ≠ 0) :
    traceTerm P (pack A) (pack B) = (A⁻¹ * B).trace := by
  rw [traceTerm,inverseCols_eq P _ ha]
  simp only [RuntimeDet.pack,RuntimeEllipsoid.zip_fn,List.map_ofFn,List.sum_ofFn,
    Function.comp_def,RuntimeEllipsoid.dot,transpose_apply,Matrix.trace,diag_apply,Matrix.mul_apply]
  exact Finset.sum_comm

theorem entries_trace {V ι : Type} [Fintype ι] [DecidableEq ι] (A B : Matrix V V ℚ)
    (ha : (A.map (fun q => (q : ℝ))).PosDef) (r : ι → V) (hr : Function.Injective r)
    (l : List V) (hd : l.Nodup) (he : ∀ x, x ∈ l ↔ ∃ i, r i = x) :
    traceTerm P (entries l A) (entries l B) =
      ((A.submatrix r r)⁻¹ * B.submatrix r r).trace := by
  have hi : Function.Injective l.get := fun _ _ h => hd.get_inj_iff.mp h
  have hh (i : Fin l.length) : ∃ x, r x = l.get i := (he _).mp (List.get_mem _ _)
  choose u hu using hh
  have hin : Function.Injective u := by
    intro i j h
    exact hi (by rw [← hu,← hu,h])
  have hsur : Function.Surjective u := by
    intro i
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp ((he _).mpr ⟨i,rfl⟩)
    exact ⟨j,hr ((hu j).trans hj)⟩
  let e := Equiv.ofBijective u ⟨hin,hsur⟩
  have hmat (M : Matrix V V ℚ) : M.submatrix l.get l.get =
      (M.submatrix r r).submatrix e e := by
    rw [Matrix.submatrix_submatrix,show r ∘ e = l.get from funext hu]
  have hdet := RuntimeDet.det_ne_zero (A.submatrix l.get l.get) (ha.submatrix hi)
  rw [entries_pack,entries_pack,traceTerm_eq P _ _ hdet,hmat A,hmat B,
    Matrix.inv_submatrix_equiv,Matrix.submatrix_mul_equiv]
  exact e.sum_comp (fun i => ((A.submatrix r r)⁻¹ * B.submatrix r r) i i)

section Correctness
open Threshold Midpoint Midpoint.Program
variable {E G D : Type} [Fintype E] [DecidableEq E]

theorem products_eq (z y : E → ℚ) (U F : Finset E) :
    products (data z) (data y) (code U) (code F) = ∑ i ∈ F ∩ U, z i * y i := by
  simp only [products,data,code_eq,List.length_ofFn,Runtime.tabulate_eq,Runtime.lookup,
    List.sum_ofFn,Bool.and_eq_true,decide_eq_true_eq,← Finset.mem_inter]
  rw [(Fintype.equivFin E).symm.sum_comp (fun i => if i ∈ F ∩ U then z i * y i else 0),
    ← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]

noncomputable def unshifted (K : Matrix (E × Bool) (E × Bool) ℚ) :=
  entries (endpoints E) K

theorem compress_unshifted (K : Matrix (E × Bool) (E × Bool) ℚ) (F : Finset E) :
    compress (unshifted K) (code F) =
      entries ((endpoints E).filter (fun i => decide (i.1 ∈ F))) K := by
  have h : code F ++ code F = (endpoints E).map (fun i => decide (i.1 ∈ F)) := by
    simp only [code_eq,endpoints,List.map_append,List.map_ofFn,Function.comp_def]
  simp only [compress,unshifted,entries,h,select_map,List.map_map,Function.comp_def]

variable (R : Program (E × Bool) E G D) {σ : E → ℝ} (hd : R.Data σ)

include hd in
theorem trace_compress (K M : Matrix (E × Bool) (E × Bool) ℚ)
    (hk : (Optimization.realMatrix K).PosSemidef) (F : Finset E) :
    traceTerm P (compress (shifted K) (code F)) (compress (unshifted M) (code F)) =
      let r := R.endpoints F
      ((1 + K.submatrix r r)⁻¹ * M.submatrix r r).trace := by
  have hc : (1 + K).map (fun q => (q : ℝ)) = 1 + Optimization.realMatrix K := by
    ext i j
    simp [Optimization.realMatrix,Matrix.one_apply]
    split <;> simp
  have hp : ((1 + K).map (fun q => (q : ℝ))).PosDef :=
    hc.symm ▸ Matrix.PosDef.one.add_posSemidef hk
  have he (i : ↥F × Bool) : R.endpoints F i = (i.1.val,!i.2) := by
    rcases i with ⟨i,b⟩
    cases b <;> simp [Midpoint.Program.endpoints,hd.left,hd.right]
  have hi : Function.Injective (R.endpoints F) := by
    intro i j h
    rw [he,he] at h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (by simpa using congrArg Prod.snd h)
  dsimp only
  rw [compress_eq,compress_unshifted,entries_trace P _ _ hp (R.endpoints F) hi _
    ((endpoints_nodup E).filter _) ?_,Matrix.submatrix_add,
    Pi.add_apply,Pi.add_apply,Matrix.submatrix_one _ hi]
  intro i
  simp only [List.mem_filter,endpoints_mem,true_and,decide_eq_true_eq,he]
  constructor
  · intro h
    exact ⟨(⟨i.1,h⟩,!i.2),by simp⟩
  · rintro ⟨j,rfl⟩
    exact j.1.property

include hd in
theorem tangent_eq (U : Finset E) (x : Chart.K E G D → ℚ)
    (hx : R.Explicit σ U (Chart.decode R σ U (Chart.cast x))) (j : D) (F : Finset E)
    (y : Chart.K E G D → ℚ) :
    tangent P (shifted (Entropy.kernel x j)) (data (Entropy.score U x j)) (code U) (code F)
      (unshifted (Entropy.kernel y j)) (data (Entropy.score U y j)) =
        Entropy.tangent R U x j F y := by
  have hk : (Optimization.realMatrix (Entropy.kernel x j)).PosSemidef :=
    Entropy.kernel_eq R σ U x j ▸ hx.psd j
  rw [tangent,products_eq,trace_compress P R hd _ _ hk]
  rfl

end Correctness
end ThinTrees.RuntimeEntropy
