module

public import ThinTrees.ExecEntropyIndex

@[expose] public section

/-! # Tangents and entropy inequalities for a specified bin traversal

The first violated bin can depend on the ordering. The strict
separation certificate and the tolerance when no bin fails only
require that the traversal includes every bin. -/

namespace ThinTrees.RuntimeEntropy.Ordered
open RuntimeSFM Matrix
open ChartOrder (Index)
open Threshold Midpoint Midpoint.Program

variable {E G D : Type} [Fintype E] [DecidableEq E] (o : Index E)
variable (P : DenseLP.Machine)

theorem products_eq (z y : E → ℚ) (U F : Finset E) :
    products (data o z) (data o y) (code o U) (code o F) = ∑ i ∈ F ∩ U, z i * y i := by
  simp only [products,data,code_eq,List.length_ofFn,Runtime.tabulate_eq,Runtime.lookup,
    List.sum_ofFn,Bool.and_eq_true,decide_eq_true_eq,← Finset.mem_inter]
  rw [o.symm.sum_comp (fun i => if i ∈ F ∩ U then z i * y i else 0),
    ← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]

noncomputable def unshifted (K : Matrix (E × Bool) (E × Bool) ℚ) :=
  entries (endpoints o) K

theorem compress_unshifted (K : Matrix (E × Bool) (E × Bool) ℚ) (F : Finset E) :
    compress (unshifted o K) (code o F) =
      entries ((endpoints o).filter (fun i => decide (i.1 ∈ F))) K := by
  have h : code o F ++ code o F = (endpoints o).map (fun i => decide (i.1 ∈ F)) := by
    simp only [code_eq,endpoints,List.map_append,List.map_ofFn,Function.comp_def]
  simp only [compress,unshifted,entries,h,select_map,List.map_map,Function.comp_def]

variable (R : Program (E × Bool) E G D) {σ : E → ℝ} (hd : R.Data σ)

include hd in
theorem trace_compress (K M : Matrix (E × Bool) (E × Bool) ℚ)
    (hk : (Optimization.realMatrix K).PosSemidef) (F : Finset E) :
    traceTerm P (compress (shifted o K) (code o F)) (compress (unshifted o M) (code o F)) =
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
    ((endpoints_nodup o).filter _) ?_,Matrix.submatrix_add,
    Pi.add_apply,Pi.add_apply,Matrix.submatrix_one _ hi]
  intro i
  simp only [List.mem_filter,endpoints_mem o,true_and,decide_eq_true_eq,he]
  constructor
  · intro h
    exact ⟨(⟨i.1,h⟩,!i.2),by simp⟩
  · rintro ⟨j,rfl⟩
    exact j.1.property

include hd in
theorem tangent_eq (U : Finset E) (x : Chart.K E G D → ℚ)
    (hx : R.Explicit σ U (Chart.decode R σ U (Chart.cast x))) (j : D) (F : Finset E)
    (y : Chart.K E G D → ℚ) :
    tangent P (shifted o (Entropy.kernel x j)) (data o (Entropy.score U x j)) (code o U) (code o F)
      (unshifted o (Entropy.kernel y j)) (data o (Entropy.score U y j)) =
        Entropy.tangent R U x j F y := by
  have hk : (Optimization.realMatrix (Entropy.kernel x j)).PosSemidef :=
    Entropy.kernel_eq R σ U x j ▸ hx.psd j
  rw [tangent,products_eq,trace_compress o P R hd _ _ hk]
  rfl

section Scan
variable {B : Type} (tag : D → B)
    (K : D → Matrix (E × Bool) (E × Bool) ℚ) (z : D → E → ℚ)
    (U : Finset E) {ω : ℚ}

noncomputable def bins (js : List D) : List (Bin B) :=
  js.map fun j => (tag j,shifted o (K j),data o (z j))

noncomputable def report (r : D × Finset E) := (tag r.1,code o r.2)

theorem scan_eq (hω : 0 < ω) (hk : ∀ j, (Optimization.realMatrix (K j)).PosSemidef)
    (js : List D) :
    scan P (code o U) ω (bins o tag K z js) =
      let out := Midpoint.Program.scanEntropy (minimum o) U ω K z js
      (out.1,out.2.map (report o tag)) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    have h := query_eq o P (L := logApprox) (fun _ _ => logApprox_eq) (K j) (hk j) (z j) U hω
    rw [scan,bins,List.map_cons,List.map_cons,first_cons]
    rw [scan,bins] at ih
    simp only [answer,h,ih,Midpoint.Program.scanEntropy,decide_eq_true_eq]
    have lift (c : Prop) [Decidable c] (F : Finset E) (r : ℕ × Option (D × Finset E)) :
        (if c then (1,some (tag j,code o F)) else (r.1+1,r.2.map (report o tag))) =
          let out := if c then (1,some (j,F)) else (r.1+1,r.2)
          (out.1,out.2.map (report o tag)) := by split <;> rfl
    exact lift _ _ _

end Scan

noncomputable def pick (U : Finset E) (js : List D) (ω : ℚ) (x : Chart.K E G D → ℚ) :=
  (scanEntropy (minimum o) U ω (Entropy.kernel x) (Entropy.score U x) js).2

section Correct
open Optimization
variable (U : Finset E)

private theorem score_congr (x : Chart.K E G D → ℚ) (ω : ℚ)
    (minimize : (Finset E → ℤ) → Finset E) {z : D → E → ℚ}
    (hz : ∀ j e, e ∈ U → z j e = Entropy.score U x j e) (js : List D) :
    scanEntropy minimize U ω (Entropy.kernel x) z js =
    scanEntropy minimize U ω (Entropy.kernel x) (Entropy.score U x) js := by
  have hs (j : D) (h : ℚ) :
      integerScore (Entropy.kernel x j) (z j) U h = integerScore (Entropy.kernel x j) (Entropy.score U x j) U h := by
    funext F
    have he : ∑ e ∈ F ∩ U, z j e ^ 2 = ∑ e ∈ F ∩ U, Entropy.score U x j e ^ 2 :=
      Finset.sum_congr rfl fun e he => by rw [hz j e (Finset.mem_inter.mp he).2]
    rw [integerScore,integerScore,he]
  induction js with
  | nil => rfl
  | cons j js ih => simp only [scanEntropy,hs,ih]

theorem pick_spec (js : List D) (hjs : ∀ j, j ∈ js) (ω : ℚ) (x : Chart.K E G D → ℚ)
    (hd : R.Data σ) (hω : 0 < ω) (hx : R.Explicit σ U (Chart.decode R σ U (Chart.cast x))) :
    let X := Chart.decode R σ U (Chart.cast x)
    match pick o U js ω x with
    | none => ∀ j F, -(ω:ℝ) ≤ R.margin U X j F
    | some (j,F) => R.margin U X j F < 0 := by
  intro X
  have hr : RationalBins X := Chart.rational R σ U hd.sign x
  have hrz (j : D) : ∃ z : E → ℚ, X.z j = fun e => (z e:ℝ) := by
    obtain ⟨_,z,_,hz⟩ := hr j
    exact ⟨z,hz⟩
  choose z hz using hrz
  have hm : Minimizer E (minimum o) := optimal o
  have hv := (hd.scan_entropy hm hω hx (Entropy.kernel_eq R σ U x) hz js).2
  rw [score_congr U x ω (minimum o) (z := z) (by
    intro j e he
    have h := congrFun (hz j) e
    exact_mod_cast h.symm.trans (Entropy.score_eq R σ U x j he)) js] at hv
  unfold pick
  cases he : (scanEntropy (minimum o) U ω (Entropy.kernel x) (Entropy.score U x) js).2 with
  | none =>
    rw [he] at hv
    exact fun j => hv j (hjs j)
  | some p =>
    obtain ⟨j,F⟩ := p
    rw [he] at hv
    exact hv.2

noncomputable def plane (P : Program (E × Bool) E G D) (_σ : E → ℝ) (U : Finset E)
    (js : List D) (ω : ℚ) (x : Chart.K E G D → ℚ) : Option ((Chart.K E G D → ℚ) → ℚ) :=
  (pick o U js ω x).map fun p => Entropy.tangent P U x p.1 p.2

theorem plane_spec (js : List D) (hjs : ∀ j, j ∈ js) (ω : ℚ) (x : Chart.K E G D → ℚ) (hd : R.Data σ) (hω : 0 < ω)
    (hx : R.Explicit σ U (Chart.decode R σ U (Chart.cast x))) :
    let X := Chart.decode R σ U (Chart.cast x)
    match plane o R σ U js ω x with
    | none => ∀ j F, -(ω:ℝ) ≤ R.margin U X j F
    | some a => ∃ F, AffineTest F ∧
        (∀ y, (a y:ℝ) = F (Chart.decode R σ U (Chart.cast y))) ∧
        ∀ Y, R.Feasible σ U Y → F X < F Y := by
  intro X
  have hv := pick_spec o R U js hjs ω x hd hω hx
  dsimp only at hv
  unfold plane
  cases he : pick o U js ω x with
  | none => rw [he] at hv; exact hv
  | some p =>
    obtain ⟨j,F⟩ := p
    rw [he] at hv
    change R.margin U X j F < 0 at hv
    refine ⟨R.entropyPlane U X j F,entropyPlane_affine j F,
      Entropy.tangent_eq R σ U x j F,fun Y hy => ?_⟩
    linarith only [hy.margin j F, entropyPlane_support hx hy.explicit j F, hv]

end Correct
end ThinTrees.RuntimeEntropy.Ordered
