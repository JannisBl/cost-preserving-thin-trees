module

public import ThinTrees.RuntimeEntropyRows
public import ThinTrees.RuntimeEntropyPSD

@[expose] public section

/-! # Ordered midpoint threshold separation

The program input consists of the sparse explicit rows in scan order,
the two index counts, and the free-set mask. The machine reads an
arbitrary target, tolerance and center. A negative row yields its
outward normal. Otherwise the machine runs entropy separation.
-/

namespace ThinTrees.RuntimeThreshold
open Turing.MultiTapeTM ComputableInPolyTime
open RuntimeEntropy (Fields encFields outward code)
open RuntimeEllipsoid (vector Answer encAnswer)
open DenseLP.Binary (encVec)
open Midpoint Midpoint.Program Threshold

abbrev Line := Bool × Expr × Fields
abbrev encLine := encProd encBool (encProd encExpr encFields)

variable (M : DenseLP.Machine)

def valueAt (b : ℚ) (x : List ℚ) (r : Line) (y : List ℚ) :=
  if r.1 then quadratic M r.2.2 x y else val b x y r.2.1

def negative (rows : List Line) (b : ℚ) (x : List ℚ) :=
  rows.find? fun r => decide (valueAt M b x r x < 0)

def separate (rows : List Line) (g d : ℕ) (u : List Bool) (b ω : ℚ) (x : List ℚ) : Answer :=
  (negative M rows b x).elim (RuntimeEntropy.separate M g d u ω x)
    (fun r => (false,outward x.length (valueAt M b x r)))

section Time
variable {X : Type} {enc : X ↪ List Bool} {x y : X → List ℚ} {b ω : X → ℚ}
    {r : X → Line} {rs : X → List Line} {g d : X → ℕ} {u : X → List Bool}

theorem valueAt_time (hb : ComputableInPolyTime b enc encRat)
    (hx : ComputableInPolyTime x enc encVec) (hr : ComputableInPolyTime r enc encLine)
    (hy : ComputableInPolyTime y enc encVec) :
    ComputableInPolyTime (fun i => valueAt M (b i) (x i) (r i) (y i)) enc encRat :=
  hr.fst'.ite (quadratic_time M hr.snd'.snd' hx hy) (val_time hb hx hy hr.snd'.fst')

theorem negative_time (hr : ComputableInPolyTime rs enc (encList encLine))
    (hb : ComputableInPolyTime b enc encRat) (hx : ComputableInPolyTime x enc encVec) :
    ComputableInPolyTime (fun i => negative M (rs i) (b i) (x i)) enc (encSilentOption encLine) := by
  have hp := fst enc encLine
  exact findWithInput (test := fun i r => decide (valueAt M (b i) (x i) r (x i) < 0)) hr
    (rat_lt' (valueAt_time M (hb.comp hp) (hx.comp hp) (snd _ _) (hx.comp hp)) (const 0))

theorem separate_time (hr : ComputableInPolyTime rs enc (encList encLine))
    (hg : ComputableInPolyTime g enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hu : ComputableInPolyTime u enc encBits) (hb : ComputableInPolyTime b enc encRat)
    (hω : ComputableInPolyTime ω enc encRat) (hx : ComputableInPolyTime x enc encVec) :
    ComputableInPolyTime (fun i => separate M (rs i) (g i) (d i) (u i) (b i) (ω i) (x i))
      enc encAnswer := by
  have hp := fst enc encLine
  have hq := snd enc encLine
  have hc := fst (encProd enc encLine) encVec
  have he := valueAt_time M ((hb.comp hp).comp hc) ((hx.comp hp).comp hc) (hq.comp hc)
    (snd (encProd enc encLine) encVec)
  have hn := RuntimeEntropy.outward_time (X := X × Line)
    (f := fun i => valueAt M (b i.1) (x i.1) i.2) (length_list' (hx.comp hp)) he
  exact optionElimWithInput (encC := encAnswer)
    (body := fun i r => (false,outward (x i).length (valueAt M (b i) (x i) r)))
    (negative_time M hr hb hx) (RuntimeEntropy.separate_time M hg hd hu hω hx)
    ((const false).prod hn)

end Time

section Correctness
variable {E G D : Type} [Fintype E] [DecidableEq E] [Fintype G] [Fintype D]
    (e : Fin (Fintype.card (Chart.K E G D)) ≃ Chart.K E G D)
    (R : Program (E × Bool) E G D) (σ : E → ℝ) (U : Finset E)

noncomputable def line (r : Row E G D) : Line :=
  match r with
  | .psd j => (true,[],pivots e j)
  | _ => (false,compile e R σ U r,[],[])

noncomputable def rows := Finset.univ.toList.map (line e R σ U)

theorem valueAt_eq (b : ℚ) (x : Chart.K E G D → ℚ) (r : Row E G D)
    (y : Chart.K E G D → ℚ) :
    valueAt M b (vector e x) (line e R σ U r) (vector e y) = ratValue R σ U b x r y := by
  by_cases h : ∃ j, r = Row.psd j
  · obtain ⟨j,rfl⟩ := h
    exact quadratic_eq M e j x y
  have he : line e R σ U r = (false,compile e R σ U r,[],[]) := by
    cases r <;> try rfl
    exact (h ⟨_,rfl⟩).elim
  rw [he]
  exact compile_eq e R σ U b x y r (fun j hj => h ⟨j,hj⟩)

theorem negative_eq (b : ℚ) (x : Chart.K E G D → ℚ) :
    negative M (rows e R σ U) b (vector e x) =
      (violation R σ U b x).map (line e R σ U) := by
  simp only [negative,rows,List.find?_map,Function.comp_def,valueAt_eq,violation]

theorem separate_eq [DecidableEq (Chart.K E G D)] (hd : R.Data σ) (hc : Coeffs R)
    (b : ℚ) {ω : ℚ} (hω : 0 < ω) (x : Chart.K E G D → ℚ) :
    let a := (RuntimeEntropy.ChartOrder.chart E G D).symm
    separate M (rows a R σ U) (Fintype.card G) (Fintype.card D) (code U) b ω (vector a x) =
      RuntimeEllipsoid.report a ((Threshold.scan R σ U b ω x).map Chart.outward) := by
  intro a
  rw [separate,negative_eq,Threshold.scan]
  cases hr : violation R σ U b x with
  | some r =>
    have he := RuntimeEntropy.outward_eq a (valueAt_eq M a R σ U b x r)
    rw [RuntimeEllipsoid.vector_length]
    exact Prod.ext rfl he
  | none =>
    have hv := violation_spec R σ U b x
    rw [hr] at hv
    have hall (r : Row E G D) :
        0 ≤ value R σ U b x r (Chart.decode R σ U (Chart.cast x)) := by
      rw [← ratValue_cast R σ U b x r x hc hd.sign]
      exact Rat.cast_nonneg.mpr (hv r)
    exact RuntimeEntropy.separate_eq M R hd U hω x (complete R σ U b x hall).1

end Correctness
end ThinTrees.RuntimeThreshold
