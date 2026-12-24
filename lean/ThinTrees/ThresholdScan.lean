module

public import ThinTrees.ThresholdRatValue
public import ThinTrees.ThresholdEntropy
public import ThinTrees.ThresholdValidity

@[expose] public section

/-! # The single-center midpoint separation procedure

Scan the explicit rows in finite enumeration order. Return the rational
affine evaluator for the first negative row. If every row passes, use
the entropy algorithm on the same point.
-/

noncomputable section
namespace ThinTrees.Threshold
open Midpoint Midpoint.Program

section General
variable {E G D : Type} [Fintype E] [Fintype G] [Fintype D] [DecidableEq E]
    (P : Program (E × Bool) E G D) (σ : E → ℝ) (U : Finset E)

def violation (β : ℚ) (x : Chart.K E G D → ℚ) : Option (Row E G D) :=
  Finset.univ.toList.find? fun r => decide (ratValue P σ U β x r x < 0)

def scan : Tests E G D := fun β ω x =>
  match violation P σ U β x with
  | some r => some (ratValue P σ U β x r)
  | none => entropy P σ U ω x

theorem violation_spec (β : ℚ) (x : Chart.K E G D → ℚ) :
    match violation P σ U β x with
    | some r => ratValue P σ U β x r x < 0
    | none => ∀ r, 0 ≤ ratValue P σ U β x r x := by
  cases hv : violation P σ U β x with
  | none =>
    intro r
    unfold violation at hv
    exact le_of_not_gt (fun h => List.find?_eq_none.mp hv r (by simp) (decide_eq_true h))
  | some r =>
    unfold violation at hv
    have h := List.find?_some hv
    exact of_decide_eq_true h

theorem scan_correct (hd : P.Data σ) (h : Coeffs P) : Local P σ U (scan P σ U) := by
  intro β ω hω _ x X _ _ _
  have hv := violation_spec P σ U β x
  have he (r : Row E G D) (y) := ratValue_cast P σ U β x r y h hd.sign
  unfold scan
  cases hr : violation P σ U β x with
  | some r =>
    rw [hr] at hv
    have hn : value P σ U β x r X < 0 := by
      unfold X
      rw [← he r x]
      exact_mod_cast (show ratValue P σ U β x r x < 0 from hv)
    exact ⟨value P σ U β x r,value_affine P σ U β x r,he r,
      fun Y hy hb => hn.trans_le (value_valid P σ U β x r Y hy hb)⟩
  | none =>
    rw [hr] at hv
    have hall (r : Row E G D) : 0 ≤ value P σ U β x r X := by
      unfold X
      rw [← he r x]
      exact Rat.cast_nonneg.mpr (hv r)
    obtain ⟨hx,hb⟩ := complete P σ U β x hall
    have ht := entropy_spec P σ U ω x hd hω hx
    dsimp only at ht
    cases ht' : entropy P σ U ω x with
    | none =>
      rw [ht'] at ht
      exact ⟨hx,hb,ht⟩
    | some a =>
      rw [ht'] at ht
      obtain ⟨F,hf,hc,hs⟩ := ht
      exact ⟨F,hf,hc,fun Y hy _ => hs Y hy⟩

end General

section Prize
open Marginal PrizeAlgorithm

variable {G D : Type} [Fintype G] [Fintype D]
variable {m : ℕ} {O : Label m}
    (P : Program (↥O × Bool) ↥O G D)

omit [Fintype G] [Fintype D] in
/-- The rational row computation evaluates precisely the affine row in
the real specification. Its only real inputs are program data and signs. -/
theorem ratValue_eq (σ : ↥O → ℝ) (U : Finset ↥O) (β : ℚ)
    (x : Chart.K ↥O G D → ℚ) (r : Row ↥O G D) (y : Chart.K ↥O G D → ℚ)
    (h : RationalData P) (hs : ∀ i, σ i = 1 ∨ σ i = -1) :
    ratValue P σ U β x r y = repr (value P σ U β x r (Chart.decode P σ U (Chart.cast y))) := by
  have hr := (value_rat P σ U β x r y h hs).repr_eq
  obtain ⟨hc,hε,hp,hq,ht⟩ := h
  exact Rat.cast_injective (α := ℝ)
    ((ratValue_cast P σ U β x r y ⟨hc,hε,hp,hq,ht⟩ hs).trans hr.symm)

theorem scan_local (σ : ↥O → ℝ) (U : Finset ↥O)
    (hd : P.Data σ) (h : RationalData P) : Local P σ U (scan P σ U) := by
  obtain ⟨hc,hε,hp,hq,ht⟩ := h
  exact scan_correct P σ U hd ⟨hc,hε,hp,hq,ht⟩

theorem scan_separates (ord : Active.Order O) (hs : P.RootSetup ord) (h : RationalData P)
    (hl : ∀ e, P.left e = (e,false)) (hr : ∀ e, P.right e = (e,true)) (U R : Label m) :
    Separates P (signs O R) (free O U) (directions (scan P (signs O R) (free O U))) := by
  have hd : P.Data (signs O R) := by
    refine ⟨hs.eps_le,?_,hs.grid_max,hs.bin_pos,hl,hr,?_⟩
    · intro e
      refine ⟨hs.prizes e,?_⟩
      rw [← hs.normalized]
      exact Finset.single_le_sum (fun i _ => P.prize_nn i) (Finset.mem_univ _)
    intro e
    unfold signs
    split <;> simp
  exact (scan_local P _ _ hd h).separates

end Prize
end ThinTrees.Threshold
