module

public import ThinTrees.RuntimeEntropyLibrary
public import ThinTrees.RuntimeCutMasks

@[expose] public section

/-! # An explicit row description shared by all sign assignments

Each local row reads at most one sign and free-set bit. For a Bessel
row, retain the terms supported on free indices and sum them in fixed
order. Thus changing the signs or the set of free edges never calls
the row compiler again. -/

namespace ThinTrees.RuntimeThreshold
open Midpoint Midpoint.Program Marginal
open Turing.MultiTapeTM ComputableInPolyTime
open RuntimeEntropy (code)
open ThinTrees.Runtime (maskOf mask_lookup)
open RuntimeEllipsoid (vector)

abbrev Piece := ℕ × Expr × Expr × Expr
abbrev encPiece := encProd encUnary (encProd encExpr (encProd encExpr encExpr))
abbrev Template := Line × List Piece
abbrev encTemplate := encProd encLine (encList encPiece)

def select (u s : List Bool) (p : Piece) :=
  if u.getD p.1 false then p.2.1 else if s.getD p.1 false then p.2.2.1 else p.2.2.2

def realize (u s : List Bool) (t : Template) : Line :=
  (t.1.1,t.1.2.1 ++ t.2.flatMap (select u s),t.1.2.2)

section Data
noncomputable section
variable {n : ℕ} {O : Label n} {G D : Type} [Fintype G] [Fintype D]
    (e : Fin (Fintype.card (Chart.K ↥O G D)) ≃ Chart.K ↥O G D)
    (R : Program (↥O × Bool) ↥O G D) (U S : Label n)

def choice (r : Threshold.Row ↥O G D) (i : ↥O) : Piece :=
  (i.val.val,compile e R (signs O ∅) {i} r,compile e R (signs O {i.val}) ∅ r,
    compile e R (signs O ∅) ∅ r)

def fill (a : G) (i : ↥O) : Piece :=
  let x := wire e true (.inr (.inr (.inl (a,.inr (.inr i)))))
  let y := wire e false (.inr (.inr (.inl (a,.inr (.inr i)))))
  (i.val.val,times (lit (-(2:ℚ)⁻¹)) (minus (times (times (lit 2) x) y) (times x x)),[],[])

def template (r : Threshold.Row ↥O G D) : Template :=
  match r with
  | .own a => ((false,[],[],[]),[choice e R r (R.edge a)])
  | .tangent _ _ i => ((false,[],[],[]),[choice e R r i])
  | .score _ i => ((false,[],[],[]),[choice e R r i])
  | .bessel a => (line e R (signs O ∅) ∅ r,Finset.univ.toList.map (fill e a))
  | _ => (line e R (signs O ∅) ∅ r,[])

theorem chosen (r : Threshold.Row ↥O G D) (i : ↥O) :
    select (maskOf U) (maskOf S) (choice e R r i) =
      compile e R (signs O (if i.val ∈ U then ∅ else if i.val ∈ S then {i.val} else ∅))
        (if i.val ∈ U then {i} else ∅) r := by
  simp only [select,choice,mask_lookup,decide_eq_true_eq]
  split <;> first | rfl | split <;> rfl

theorem fill_eq (a : G) (i : ↥O) (b : ℚ) (x y : Chart.K ↥O G D → ℚ) :
    val b (vector e x) (vector e y) (select (maskOf U) (maskOf S) (fill e a i)) =
      let X := Threshold.ratPoint R (signs O S) (free O U) x
      let Y := Threshold.ratPoint R (signs O S) (free O U) y
      if i ∈ free O U then -(2:ℚ)⁻¹ * (2 * X.r a i * Y.r a i - X.r a i ^ 2) else 0 := by
  by_cases h : i.val ∈ U
  · simp only [select,fill,mask_lookup,h,decide_true,ite_true,val_times,val_lit,val_minus,
      val_wire,Bool.false_eq_true,ite_false,Threshold.ratPoint,free,Finset.mem_subtype,pow_two]
  · simp only [select,fill,mask_lookup,decide_eq_true_eq]
    simp [h,free,val]

theorem bessel (a : G) (b : ℚ) (x y : Chart.K ↥O G D → ℚ) :
    val b (vector e x) (vector e y) ((Finset.univ.toList.map (fill e a)).flatMap
      (select (maskOf U) (maskOf S))) =
      let X := Threshold.ratPoint R (signs O S) (free O U) x
      let Y := Threshold.ratPoint R (signs O S) (free O U) y
      (-(2:ℚ)⁻¹) * ∑ i ∈ free O U, (2 * X.r a i * Y.r a i - X.r a i ^ 2) := by
  rw [List.flatMap_map]
  change val b _ _ (total Finset.univ (select (maskOf U) (maskOf S) ∘ fill e a)) = _
  simp only [val_total,Function.comp_def,fill_eq e R U S,← Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.mul_sum]

set_option maxHeartbeats 1600000 in
theorem realize_eq (M : DenseLP.Machine) (b : ℚ) (x : Chart.K ↥O G D → ℚ)
    (r : Threshold.Row ↥O G D) (y : Chart.K ↥O G D → ℚ) :
    valueAt M b (vector e x) (realize (maskOf U) (maskOf S) (template e R r)) (vector e y) =
      Threshold.ratValue R (signs O S) (free O U) b x r y := by
  have hc (r : Threshold.Row ↥O G D) (i : ↥O) (hr : ∀ d, r ≠ .psd d) :
      val b (vector e x) (vector e y) (select (maskOf U) (maskOf S) (choice e R r i)) =
        Threshold.ratValue R
          (signs O (if i.val ∈ U then ∅ else if i.val ∈ S then {i.val} else ∅))
          (if i.val ∈ U then {i} else ∅) b x r y := by
    rw [chosen,compile_eq e _ _ _ _ _ _ _ hr]
  cases r
  case bessel a =>
    simp only [template,realize,valueAt,line,Bool.false_eq_true,ite_false,val_append,
      bessel e R U S,compile_eq e R (signs O ∅) ∅ b x y (.bessel a) (by simp),
      Threshold.ratValue,Finset.sum_empty,Threshold.ratPoint]
    ring
  case own a =>
    simp only [template,realize,valueAt,Bool.false_eq_true,ite_false,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.nil_append,hc (.own a) _ (by simp)]
    by_cases hu : (R.edge a).val ∈ U <;> by_cases hs : (R.edge a).val ∈ S <;>
      simp [Threshold.ratValue,Threshold.ratPoint,free,signs,hu,hs]
  case tangent a c i =>
    simp only [template,realize,valueAt,Bool.false_eq_true,ite_false,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.nil_append,hc (.tangent a c i) _ (by simp)]
    by_cases hu : i.val ∈ U <;> by_cases hs : i.val ∈ S <;>
      simp [Threshold.ratValue,Threshold.ratPoint,free,signs,hu,hs]
  case score d i =>
    simp only [template,realize,valueAt,Bool.false_eq_true,ite_false,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.nil_append,hc (.score d i) _ (by simp)]
    by_cases hu : i.val ∈ U <;> by_cases hs : i.val ∈ S <;>
      simp [Threshold.ratValue,Threshold.ratPoint,free,signs,hu,hs]
  all_goals
    simp only [template,realize,List.flatMap_nil,List.append_nil,Prod.mk.eta,valueAt_eq]
    rfl

end
end Data
end ThinTrees.RuntimeThreshold
