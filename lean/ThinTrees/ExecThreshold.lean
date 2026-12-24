module

public import ThinTrees.ExecPivot

@[expose] public section

/-! # Ordered weak feasibility for the midpoint problem

The scan may use any complete list of rows. The same row evaluator
is used for the sign test and the cut normal. Only when all explicit
tests pass is the entropy scan called. -/

noncomputable section
namespace ThinTrees.ExecTemplate
open Midpoint Midpoint.Program
open RuntimeEntropy.ChartOrder (Index)
open RuntimeEllipsoid (vector)
open RuntimeThreshold (valueAt Line)
open Threshold (Row)
open scoped Classical

variable {E G D : Type} [Fintype E] [DecidableEq E] [Fintype G] [Fintype D]
    (e : Index E) (g : Index G) (d : Index D)
    (R : Program (E × Bool) E G D) (σ : E → ℝ) (U : Finset E)
    (rs : List (Row E G D))

def failed (b : ℚ) (x : Chart.K E G D → ℚ) :=
  rs.find? fun r => decide (eval e R σ U b x r x < 0)

def tests : Threshold.Tests E G D := fun b ω x =>
  match failed e R σ U rs b x with
  | some r => some (eval e R σ U b x r)
  | none => RuntimeEntropy.Ordered.plane e R σ U (List.ofFn d.symm) ω x

variable (hall : ∀ r, r ∈ rs) (hd : R.Data σ) (hc : Threshold.Coeffs R)

omit [Fintype G] in
include hall hd hc in
theorem sound : Threshold.Local R σ U (tests e d R σ U rs) := by
  intro b ω hω _ x X _ _ _
  have he (r : Row E G D) (y) := eval_cast e R σ U b x r y hc hd.sign
  unfold tests
  cases h : failed e R σ U rs b x with
  | some r =>
    unfold failed at h
    have neg := List.find?_some h
    have hn : semantic e R σ U b x r X < 0 := by
      unfold X
      rw [← he r x]
      have hh : eval e R σ U b x r x < 0 := of_decide_eq_true neg
      exact_mod_cast hh
    exact ⟨semantic e R σ U b x r,semantic_affine e R σ U b x r,he r,
      fun Y hy hb => hn.trans_le (valid e R σ U b x r Y hy hb)⟩
  | none =>
    have ha (r : Row E G D) : 0 ≤ semantic e R σ U b x r X := by
      unfold X
      rw [← he r x]
      refine Rat.cast_nonneg.mpr (le_of_not_gt fun hn => ?_)
      exact List.find?_eq_none.mp h r (hall r) (decide_eq_true hn)
    obtain ⟨hx,hb⟩ := complete e R σ U b x ha
    have hh := RuntimeEntropy.Ordered.plane_spec e R U (List.ofFn d.symm)
      (fun j => List.mem_ofFn.mpr ⟨_,d.symm_apply_apply j⟩) ω x hd hω hx
    dsimp only at hh
    cases hv : RuntimeEntropy.Ordered.plane e R σ U (List.ofFn d.symm) ω x with
    | none => rw [hv] at hh; exact ⟨hx,hb,hh⟩
    | some a =>
      rw [hv] at hh
      obtain ⟨F,hf,hc',hs⟩ := hh
      exact ⟨F,hf,hc',fun Y hy _ => hs Y hy⟩

variable (M : DenseLP.Machine) (f : Row E G D → Line)
  (hf : ∀ b x j y, valueAt M b (vector (chart e g d).symm x)
    (f j) (vector (chart e g d).symm y) = eval e R σ U b x j y)

include hall hd hc hf

theorem execute_eq (ε b ω r : ℚ) (hω : 0 < ω) :
    RuntimeThreshold.execute M (rs.map f) (Fintype.card G) (Fintype.card D)
      (RuntimeEntropy.Ordered.code e U) ε b ω r =
    Threshold.execute ε (Threshold.directions (tests e d R σ U rs)) b ω r := by
  let a := (chart e g d).symm
  have hn : PrizeAlgorithm.coords (RuntimeEntropy.Ordered.code e U).length
      (Fintype.card G) (Fintype.card D) = Fintype.card (Chart.K E G D) := by
    rw [RuntimeEntropy.Ordered.code_eq,List.length_ofFn]
    exact (PrizeAlgorithm.variable_count E G D).symm
  rw [RuntimeThreshold.execute,hn,Threshold.execute]
  refine RuntimeEllipsoid.test_spec a
    (f := RuntimeThreshold.separate M (rs.map f) (Fintype.card G) (Fintype.card D)
      (RuntimeEntropy.Ordered.code e U) b ω)
    (o := Threshold.directions (tests e d R σ U rs) b ω) ?_ _
  intro x
  have he (j y) : valueAt M b (vector a x) (f j) (vector a y) =
      eval e R σ U b x j y := hf b x j y
  have hr : RuntimeThreshold.negative M (rs.map f) b (vector a x) =
      (failed e R σ U rs b x).map f := by
    simp only [RuntimeThreshold.negative,List.find?_map,Function.comp_def,he,failed]
  rw [RuntimeThreshold.separate,hr,Threshold.directions,tests]
  cases hh : failed e R σ U rs b x with
  | some j =>
    rw [RuntimeEllipsoid.vector_length]
    exact Prod.ext rfl (RuntimeEntropy.outward_eq a (he j))
  | none =>
    have ha (j) : 0 ≤ semantic e R σ U b x j (Chart.decode R σ U (Chart.cast x)) := by
      rw [← eval_cast e R σ U b x _ _ hc hd.sign]
      exact Rat.cast_nonneg.mpr (le_of_not_gt fun h =>
        List.find?_eq_none.mp hh j (hall j) (decide_eq_true h))
    exact RuntimeEntropy.Ordered.separate_eq e g d M R hd U hω x
      (complete e R σ U b x ha).1

theorem gls {ε : ℚ} (hε : (ε:ℝ) = R.ε) :
    R.GLS σ U (RuntimeThreshold.execute M (rs.map f) (Fintype.card G)
      (Fintype.card D) (RuntimeEntropy.Ordered.code e U) ε) := by
  intro b ω r hω hu hr hb hs
  rw [execute_eq e g d R σ U rs hall hd hc M f hf _ _ _ _ hω]
  exact Threshold.gls R σ U hε hd.sign _ (sound e d R σ U rs hall hd hc).separates
    b ω r hω hu hr hb hs

end ThinTrees.ExecTemplate
