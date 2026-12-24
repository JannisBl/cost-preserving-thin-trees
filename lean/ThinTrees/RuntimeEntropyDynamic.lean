module

public import ThinTrees.RuntimeEntropyTemplate

@[expose] public section

/-! # Midpoint estimates with dynamic free and fixed masks

A single row description and edge numbering serve every query from
the signed move search on the same midpoint program. Both masks are
indexed by the original edge labels. -/

namespace ThinTrees.RuntimeThreshold
open Midpoint Midpoint.Program Marginal
open Turing.MultiTapeTM ComputableInPolyTime
open RuntimeEntropy (code)
open ThinTrees.Runtime (maskOf mask_lookup)
open RuntimeEllipsoid (vector)
open scoped Classical

abbrev Description := List ℕ × List Template
abbrev encDescription := encProd (encList encUnary) (encList encTemplate)

def restrict (ids : List ℕ) (u : List Bool) := ids.map fun i => u.getD i false

variable (M : DenseLP.Machine)

def dynamic (a : Description) (g d : ℕ) (u s : List Bool) (ε m r : ℚ) :=
  halfEstimate M (a.2.map (realize u s)) g d (restrict a.1 u) ε m r

section Time
variable {X : Type} {enc : X ↪ List Bool} {u s : X → List Bool}
    (hu : ComputableInPolyTime u enc encBits) (hs : ComputableInPolyTime s enc encBits)

include hu hs

theorem realize_time {t : X → Template} (ht : ComputableInPolyTime t enc encTemplate) :
    ComputableInPolyTime (fun i => realize (u i) (s i) (t i)) enc encLine := by
  have hp := fst enc encPiece
  have hq := snd enc encPiece
  have h := (bitsGetDWithInput (hu.comp hp) hq.fst' false).ite hq.snd'.fst'
    ((bitsGetDWithInput (hs.comp hp) hq.fst' false).ite hq.snd'.snd'.fst' hq.snd'.snd'.snd')
  have he := flatMapWithInput (f := fun i => select (u i) (s i)) ht.snd' h
  exact ht.fst'.fst'.prod ((listAppend' ht.fst'.snd'.fst' he).prod ht.fst'.snd'.snd')

theorem dynamic_time {a : X → Description} {g d : X → ℕ} {ε m r : X → ℚ}
    (ha : ComputableInPolyTime a enc encDescription)
    (hg : ComputableInPolyTime g enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (he : ComputableInPolyTime ε enc encRat) (hm : ComputableInPolyTime m enc encRat)
    (hr : ComputableInPolyTime r enc encRat) :
    ComputableInPolyTime (fun i => dynamic M (a i) (g i) (d i) (u i) (s i) (ε i) (m i) (r i))
      enc encRat := by
  have hp := fst enc encTemplate
  have ht := mapWithInput (f := fun i => realize (u i) (s i)) ha.snd'
    (realize_time (hu.comp hp) (hs.comp hp) (snd _ _))
  have hw := mapWithInput (f := fun i j => (u i).getD j false) ha.fst'
    (bitsGetDWithInput (hu.comp (fst _ _)) (snd _ _) false)
  exact halfEstimate_time M ht hg hd ((bits_encList_polyTime encBool).2.comp hw) he hm hr

end Time

abbrev DynamicInput := Description × ℕ × ℕ × List Bool × List Bool × ℚ × ℚ × ℚ
abbrev encDynamic := encProd encDescription (encProd encUnary (encProd encUnary
  (encProd encBits (encProd encBits (encProd encRat (encProd encRat encRat))))))

def moveEstimate (p : DynamicInput) :=
  dynamic M p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
    p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2

theorem moveEstimate_time : ComputableInPolyTime (moveEstimate M) encDynamic encRat := by
  have h := id' (encIn := encDynamic)
  have hu := h.snd'.snd'.snd'
  have hs := hu.snd'
  exact dynamic_time M hu.fst' hs.fst' h.fst' h.snd'.fst' h.snd'.snd'.fst' hs.snd'.fst'
    hs.snd'.snd'.fst' hs.snd'.snd'.snd'

theorem execute_custom_eq {E G D : Type} [Fintype E] [DecidableEq E] [Fintype G] [Fintype D]
    (R : Program (E × Bool) E G D) (σ : E → ℝ) (U : Finset E)
    (hd : R.Data σ) (hc : Threshold.Coeffs R)
    (f : Threshold.Row E G D → Line)
    (hf : ∀ b x j y,
      let a := (RuntimeEntropy.ChartOrder.chart E G D).symm
      valueAt M b (vector a x) (f j) (vector a y) = Threshold.ratValue R σ U b x j y)
    (ε b ω r : ℚ) (hω : 0 < ω) :
    execute M (Finset.univ.toList.map f) (Fintype.card G) (Fintype.card D) (code U) ε b ω r =
      Threshold.execute ε (Threshold.directions (Threshold.scan R σ U)) b ω r := by
  let a := (RuntimeEntropy.ChartOrder.chart E G D).symm
  let rs := Finset.univ.toList.map f
  have hn : PrizeAlgorithm.coords (code U).length (Fintype.card G) (Fintype.card D) =
      Fintype.card (Chart.K E G D) := by
    rw [RuntimeEntropy.code_eq,List.length_ofFn]
    exact (PrizeAlgorithm.variable_count E G D).symm
  rw [execute,hn,Threshold.execute]
  refine RuntimeEllipsoid.test_spec a
    (f := separate M rs (Fintype.card G) (Fintype.card D) (code U) b ω)
    (o := Threshold.directions (Threshold.scan R σ U) b ω) ?_ _
  intro x
  have he (j y) : valueAt M b (vector a x) (f j) (vector a y) =
      Threshold.ratValue R σ U b x j y := hf b x j y
  have hr : negative M rs b (vector a x) =
      (Threshold.violation R σ U b x).map f := by
    simp only [rs,negative,List.find?_map,Function.comp_def,he,Threshold.violation]
  rw [separate,hr,Threshold.directions,Threshold.scan]
  cases hh : Threshold.violation R σ U b x with
  | some j =>
    rw [RuntimeEllipsoid.vector_length]
    exact Prod.ext rfl (RuntimeEntropy.outward_eq a (he j))
  | none =>
    have hv := Threshold.violation_spec R σ U b x
    rw [hh] at hv
    have hall (j : Threshold.Row E G D) :
        0 ≤ Threshold.value R σ U b x j
          (Chart.decode R σ U (Chart.cast x)) := by
      rw [← Threshold.ratValue_cast _ _ _ _ _ _ _ hc hd.sign]
      exact Rat.cast_nonneg.mpr (hv j)
    exact RuntimeEntropy.separate_eq M R hd _ hω x (Threshold.complete _ _ _ _ _ hall).1

section Correctness
variable {n : ℕ} {O : Label n} {G D : Type} [Fintype G] [Fintype D]
    (R : Program (↥O × Bool) ↥O G D) (U S : Label n)
    (hd : R.Data (signs O S)) (hc : Threshold.Coeffs R)
    {ε : ℚ} (hε : (ε : ℝ) = R.ε)

noncomputable def description : Description :=
  (List.ofFn fun i => ((Fintype.equivFin ↥O).symm i).val.val,
   Finset.univ.toList.map (template (RuntimeEntropy.ChartOrder.chart ↥O G D).symm R))

theorem restrict_eq : restrict (description R).1 (maskOf U) = code (free O U) := by
  simp only [description,restrict,List.map_ofFn,Function.comp_def,mask_lookup,
    RuntimeEntropy.code_eq,free,Finset.mem_subtype]

include hd hc

theorem dynamic_execute (b ω r : ℚ) (hω : 0 < ω) :
    execute M ((description R).2.map (realize (maskOf U) (maskOf S))) (Fintype.card G)
      (Fintype.card D) (code (free O U)) ε b ω r =
    Threshold.execute ε (Threshold.directions (Threshold.scan R (signs O S) (free O U))) b ω r := by
  let a := (RuntimeEntropy.ChartOrder.chart ↥O G D).symm
  let f := realize (maskOf U) (maskOf S) ∘ template a R
  have hir : (description R).2.map (realize (maskOf U) (maskOf S)) = Finset.univ.toList.map f :=
    List.map_map
  rw [hir]
  exact execute_custom_eq M R _ _ hd hc f (realize_eq a R U S M) ε b ω r hω

include hε in
theorem dynamic_eq {m : ℚ} (hm : R.M ≤ (m : ℝ)) (hO : O.Nonempty) (r : ℚ) :
    dynamic M (description R) (Fintype.card G) (Fintype.card D)
      (maskOf U) (maskOf S) ε m r =
      MoveSearch.estimate ((PrizeAlgorithm.libraryOracles n).tests R) m r ε O U S := by
  rw [dynamic,restrict_eq,← halfEstimate_eq M R U S hd hc hε hm hO r]
  have hn : (code (free O U)).length = O.card := by rw [RuntimeEntropy.code_eq,List.length_ofFn,
    Fintype.card_coe]
  have h₁ : 1 ≤ m := by exact_mod_cast (one_le_M.trans hm : (1 : ℝ) ≤ m)
  have he : 0 < ε := by exact_mod_cast (hε.symm ▸ R.eps_pos : (0 : ℝ) < ε)
  have hsize := Finset.card_pos.mpr hO
  have hv : 0 < ε^2 / (16 * (O.card : ℚ)) := by positivity
  have hp : 0 < m := zero_lt_one.trans_le h₁
  simp only [halfEstimate,hn,estimate,upper,ite_eq_left h₁,accuracy,ite_eq_left hv,
    Midpoint.Program.optimize]
  refine congrArg (fun z => Optimization.bisect z m (ε^2 / (16 * (O.card : ℚ))))
    (funext fun b => ?_)
  rw [dynamic_execute M R U S hd hc b _ _ (by positivity),
    execute_eq M R _ _ hd hc ε b _ _ (by positivity)]

end Correctness
end ThinTrees.RuntimeThreshold
