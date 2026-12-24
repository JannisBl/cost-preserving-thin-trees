module

public import ThinTrees.ExecEntropyScan
public import ThinTrees.ExecTemplateOrder

@[expose] public section

/-! # Reading the entropy rows in the generated chart

Both the chart and the traversal come from supplied equivalences.
The matrices and gradients are those used by the machine, even when
the induced vertex order differs from the abstract finite enumeration. -/

namespace ThinTrees.RuntimeEntropy.Ordered
open Threshold Midpoint Midpoint.Program
open RuntimeEllipsoid (vector)
open ChartOrder (Index)
variable {E G D : Type} [Fintype E] [Fintype G] [Fintype D] (o : Index E)

section Coordinates
variable [DecidableEq E] (e : Fin (Fintype.card (Chart.K E G D)) ≃ Chart.K E G D)

noncomputable def fields (j : D) : Fields :=
  ((endpoints o).map fun i => (endpoints o).map fun k =>
      ((e.symm (Chart.Kidx j i k)).val,(e.symm (Chart.Kidx j k i)).val),
    List.ofFn fun i => (e.symm (.inr (.inr (.inr (j,.inr (o.symm i)))))).val)

theorem matrix_eq (x : Chart.K E G D → ℚ) (j : D) :
    matrix 1 (vector e x) (fields o e j) = unshifted o (Entropy.kernel x j) := by
  simp only [matrix,fields,List.map_map,Function.comp_def,entry_eq,unshifted,entries,
    Entropy.kernel,Chart.project]
  rfl

theorem shifted_eq (x : Chart.K E G D → ℚ) (j : D) :
    matrix 2 (vector e x) (fields o e j) = shifted o (Entropy.kernel x j) := by
  simp only [matrix,fields,List.map_map,Function.comp_def,entry_eq,shifted,entries,
    Entropy.kernel,Chart.project]
  refine List.map_congr_left (fun i _ => List.map_congr_left fun k _ => ?_)
  by_cases h : i = k <;> norm_num [h,Matrix.one_apply]

theorem scores_eq (U : Finset E) (x : Chart.K E G D → ℚ) (j : D) :
    scores (code o U) (vector e x) (fields o e j) = data o (Entropy.score U x j) := by
  simp only [scores,fields,code_eq,RuntimeEllipsoid.zip_fn,List.map_ofFn,Function.comp_def,
    vector,Runtime.lookup,Equiv.apply_symm_apply,decide_eq_true_eq,data,Entropy.score]

theorem inputs_eq (U : Finset E) (x : Chart.K E G D → ℚ) (js : List D) :
    inputs (code o U) (vector e x) (js.map (fields o e)) =
      bins o (fields o e) (Entropy.kernel x) (Entropy.score U x) js := by
  simp only [inputs,List.map_map,Function.comp_def,read,shifted_eq,scores_eq,bins]

theorem evaluate_eq (P : DenseLP.Machine) (R : Midpoint.Program (E × Bool) E G D) {σ : E → ℝ}
    (hd : R.Data σ) (U : Finset E) (x : Chart.K E G D → ℚ)
    (hx : R.Explicit σ U (Chart.decode R σ U (Chart.cast x))) (p : D × Finset E)
    (y : Chart.K E G D → ℚ) :
    evaluate P (code o U) (vector e x) (report o (fields o e) p) (vector e y) =
      Entropy.tangent R U x p.1 p.2 y := by
  simp only [evaluate,report,shifted_eq,matrix_eq,scores_eq,tangent_eq o P R hd U x hx]

theorem cut_eq [DecidableEq (Chart.K E G D)] (P : DenseLP.Machine)
    (R : Midpoint.Program (E × Bool) E G D) {σ : E → ℝ} (hd : R.Data σ)
    (U : Finset E) (js : List D) {ω : ℚ} (hω : 0 < ω) (x : Chart.K E G D → ℚ)
    (hx : R.Explicit σ U (Chart.decode R σ U (Chart.cast x))) :
    cut P (code o U) ω (js.map (fields o e)) (vector e x) =
      RuntimeEllipsoid.report e ((plane o R σ U js ω x).map Chart.outward) := by
  have hk (j : D) : (Optimization.realMatrix (Entropy.kernel x j)).PosSemidef :=
    Entropy.kernel_eq R σ U x j ▸ hx.psd j
  rw [cut,inputs_eq,scan_eq o P _ _ _ U hω hk,plane,pick]
  dsimp only
  cases (scanEntropy (minimum o) U ω (Entropy.kernel x) (Entropy.score U x) js).2 with
  | none => rfl
  | some p =>
    have he := outward_eq e (evaluate_eq o e P R hd U x hx p)
    rw [RuntimeEllipsoid.vector_length]
    exact Prod.ext rfl he

end Coordinates

open ExecTemplate (vertex chart block)

theorem vertex_map :
    (endpoints o).map (fun i => (vertex o i).val) = List.range (Fintype.card E * 2) := by
  have h₀ (i : Fin (Fintype.card E)) :
      (vertex o (o.symm i,false)).val = i.val := by
    change (o (o.symm i)).val + Fintype.card E * 0 = _
    simp
  have h₁ (i : Fin (Fintype.card E)) :
      (vertex o (o.symm i,true)).val = Fintype.card E + i.val := by
    change (o (o.symm i)).val + Fintype.card E * 1 = _
    simp [add_comm]
  have h : List.range (Fintype.card E) = List.ofFn (fun i : Fin (Fintype.card E) => i.val) := by
    simpa using Runtime.tabulate_eq (Fintype.card E) id
  rw [mul_two,List.range_add]
  simp only [endpoints,List.map_append,List.map_ofFn,Function.comp_def,h₀,h₁,h]

variable (g : Index G) (d : Index D)

theorem layout_eq (j : D) :
    layout (Fintype.card E) (Fintype.card G) (d j).val = fields o (chart o g d).symm j := by
  rw [layout,← vertex_map o,Runtime.tabulate_eq]
  simp only [fields,List.map_map,Function.comp_def,Equiv.symm_symm,chart,Chart.Kidx,
    block,ChartOrder.left,ChartOrder.right,ChartOrder.pair,Fintype.card_prod,
    Fintype.card_sum,Fintype.card_bool,Equiv.apply_symm_apply,address,pos]

theorem layouts_eq :
    layouts (Fintype.card E) (Fintype.card G) (Fintype.card D) =
      (List.ofFn d.symm).map (fields o (chart o g d).symm) := by
  simp only [layouts,Runtime.tabulate_eq,List.map_ofFn,Function.comp_def,
    ← layout_eq,Equiv.apply_symm_apply]

theorem separate_eq [DecidableEq E] [DecidableEq (Chart.K E G D)] (P : DenseLP.Machine)
    (R : Midpoint.Program (E × Bool) E G D) {σ : E → ℝ} (hd : R.Data σ)
    (U : Finset E) {ω : ℚ} (hω : 0 < ω) (x : Chart.K E G D → ℚ)
    (hx : R.Explicit σ U (Chart.decode R σ U (Chart.cast x))) :
    let e := (chart o g d).symm
    separate P (Fintype.card G) (Fintype.card D) (code o U) ω (vector e x) =
      RuntimeEllipsoid.report e ((plane o R σ U (List.ofFn d.symm) ω x).map Chart.outward) := by
  intro e
  have hh : (code o U).length = Fintype.card E := by rw [code_eq,List.length_ofFn]
  rw [separate,hh,layouts_eq o g d]
  exact cut_eq o _ P R hd U _ hω x hx

end ThinTrees.RuntimeEntropy.Ordered
