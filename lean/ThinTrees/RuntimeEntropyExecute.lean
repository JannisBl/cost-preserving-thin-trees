module

public import ThinTrees.RuntimeEntropyThreshold

@[expose] public section

/-! # Weak threshold feasibility on the multitape machine

Compute the ambient dimension and precision and use the ordered
separation machine at every rounded center. The bound charges the
explicit row descriptions together with the binary input numbers.
-/

namespace ThinTrees.RuntimeThreshold
open Turing.MultiTapeTM ComputableInPolyTime
open Midpoint Midpoint.Program
open PrizeAlgorithm (coords)
open RuntimeEntropy (code)
open scoped Classical

variable (M : DenseLP.Machine)

def execute (rs : List Line) (g d : ℕ) (u : List Bool) (ε b ω r : ℚ) :=
  let n := coords u.length g d
  RuntimeEllipsoid.test n (Threshold.precision ε r n) (separate M rs g d u b ω)

abbrev Input := List Line × ℕ × ℕ × List Bool × ℚ × ℚ × ℚ × ℚ
abbrev encInput := encProd (encList encLine) (encProd encUnary (encProd encUnary
  (encProd encBits (encProd encRat (encProd encRat (encProd encRat encRat))))))

def decideThreshold (i : Input) :=
  execute M i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2.1
    i.2.2.2.2.2.2.1 i.2.2.2.2.2.2.2

section Time
variable {X : Type} {enc : X ↪ List Bool} {n g d : X → ℕ}
    {ε b ω r : X → ℚ} {rs : X → List Line} {u : X → List Bool}

theorem coords_time (hn : ComputableInPolyTime n enc encUnary)
    (hg : ComputableInPolyTime g enc encUnary) (hd : ComputableInPolyTime d enc encUnary) :
    ComputableInPolyTime (fun i => coords (n i) (g i) (d i)) enc encUnary := by
  have hv := (unary_pow 2).comp (unary_mul' (const 2) hn)
  have hw := unary_add' hv hn
  exact unary_add' (unary_add' hw (unary_mul' hg (unary_add' (unary_add' (const 2) hv) hn)))
    (unary_mul' hd hw)

theorem width_time : ComputableInPolyTime Threshold.width encRat encUnary :=
  unary_max.comp ((binary_size.comp (intBin_natAbs.comp rat_num)).prod (binary_size.comp rat_den))

theorem precision_time (he : ComputableInPolyTime ε enc encRat)
    (hr : ComputableInPolyTime r enc encRat) (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun i => Threshold.precision (ε i) (r i) (n i)) enc encUnary := by
  have hw := width_time.comp he
  exact unary_add' (unary_add' (unary_add' (const 10) (unary_add' (const 4) (unary_add' hw hw)))
    (unary_add' (unary_add' (const 1) hn) (const 1))) (width_time.comp hr)

theorem execute_time (hs : ComputableInPolyTime rs enc (encList encLine))
    (hg : ComputableInPolyTime g enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hu : ComputableInPolyTime u enc encBits) (he : ComputableInPolyTime ε enc encRat)
    (hb : ComputableInPolyTime b enc encRat) (hω : ComputableInPolyTime ω enc encRat)
    (hr : ComputableInPolyTime r enc encRat) :
    ComputableInPolyTime (fun i => execute M (rs i) (g i) (d i) (u i) (ε i) (b i) (ω i) (r i))
      enc encBool := by
  have hn := coords_time (length_bits.comp hu) hg hd
  have hp := fst enc DenseLP.Binary.encVec
  exact RuntimeEllipsoid.test_time
    (f := fun i => separate M (rs i) (g i) (d i) (u i) (b i) (ω i)) hn
    (precision_time he hr hn) (separate_time M (hs.comp hp) (hg.comp hp) (hd.comp hp)
      (hu.comp hp) (hb.comp hp) (hω.comp hp) (snd _ _))

theorem decideThreshold_time : ComputableInPolyTime (decideThreshold M) encInput encBool := by
  have h := id' (encIn := encInput)
  have hu := h.snd'.snd'.snd'
  have he := hu.snd'
  exact execute_time M h.fst' h.snd'.fst' h.snd'.snd'.fst' hu.fst' he.fst'
    he.snd'.fst' he.snd'.snd'.fst' he.snd'.snd'.snd'

end Time

section Correctness
variable {E G D : Type} [Fintype E] [DecidableEq E] [Fintype G] [Fintype D]
    (R : Program (E × Bool) E G D) (σ : E → ℝ) (U : Finset E)
    (hd : R.Data σ) (hc : Threshold.Coeffs R)

noncomputable def explicitRows :=
  rows (RuntimeEntropy.ChartOrder.chart E G D).symm R σ U

include hd hc

theorem execute_eq (ε b ω r : ℚ) (hω : 0 < ω) :
    execute M (explicitRows R σ U) (Fintype.card G) (Fintype.card D) (code U) ε b ω r =
      Threshold.execute ε (Threshold.directions (Threshold.scan R σ U)) b ω r := by
  have hn : coords (code U).length (Fintype.card G) (Fintype.card D) =
      Fintype.card (Chart.K E G D) := by
    rw [RuntimeEntropy.code_eq,List.length_ofFn]
    exact (PrizeAlgorithm.variable_count E G D).symm
  rw [execute,hn,Threshold.execute]
  exact RuntimeEllipsoid.test_spec (RuntimeEntropy.ChartOrder.chart E G D).symm
    (o := Threshold.directions (Threshold.scan R σ U) b ω)
    (separate_eq M R σ U hd hc b hω) _

theorem gls {ε : ℚ} (hε : (ε : ℝ) = R.ε) :
    R.GLS σ U (execute M (explicitRows R σ U) (Fintype.card G) (Fintype.card D) (code U) ε) := by
  intro b ω r hω hu hr hb hs
  rw [execute_eq M R σ U hd hc ε b ω r hω]
  exact Threshold.gls R σ U hε hd.sign _ (Threshold.scan_correct R σ U hd hc).separates
    b ω r hω hu hr hb hs

end Correctness
end ThinTrees.RuntimeThreshold
