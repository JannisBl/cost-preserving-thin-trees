module

public import ThinTrees.RuntimeEntropyScore
public import ThinTrees.RuntimeEntropyLog
public import ThinTrees.ThresholdEntropy
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix

@[expose] public section

/-! # Ordered entropy separation on binary input

Combine the determinant, logarithm and integer minimization machines. The
result is the first bin and mask violating the test in `scanEntropy`, or
`none` if all bins pass. The first component records the number of bins
visited by the ordered scan. -/

namespace ThinTrees.RuntimeEntropy
open RuntimeDet RuntimeSFM DenseLP.Binary
open Turing.MultiTapeTM ComputableInPolyTime

variable {B : Type} (P : DenseLP.Machine)

abbrev Bin (B : Type) := B × Mat × List ℚ
abbrev encBin (eb : B ↪ List Bool) := encProd eb (encProd encMat encVec)

def answer (u : Word) (ω : ℚ) (b : Bin B) : Bool × B × Word :=
  let a := query P logApprox b.2.1 b.2.2 u ω
  (a.1,b.1,a.2)

def first (l : List (Bool × B × Word)) : ℕ × Option (B × Word) :=
  let i := l.findIdx Prod.fst
  (min l.length (i+1),((l.drop i).map Prod.snd).find? fun _ => true)

def scan (u : Word) (ω : ℚ) (bins : List (Bin B)) :=
  first (bins.map (answer P u ω))

section Time
variable {X : Type} {enc : X ↪ List Bool} {eb : B ↪ List Bool}

theorem first_time (e : B ↪ List Bool) :
    ComputableInPolyTime (first (B := B)) (encList (encProd encBool (encProd e encBits)))
      (encProd encUnary (encSilentOption (encProd e encBits))) := by
  let a := encProd encBool (encProd e encBits)
  have hl := id' (encIn := encList a)
  have hi := findIdxWithInput (pred := fun _ => Prod.fst) hl (snd _ _).fst'
  have hk := unary_min.comp ((length_list' hl).prod (unary_add' hi (const 1)))
  have hr := (snd encBool (encProd e encBits)).map.comp (listDropWithInput hl hi)
  exact hk.prod (findWithInput (test := fun _ _ => true) hr (const true))

theorem scan_time {u : X → Word} {ω : X → ℚ} {bins : X → List (Bin B)}
    (hu : ComputableInPolyTime u enc encBits)
    (hω : ComputableInPolyTime ω enc encRat)
    (hb : ComputableInPolyTime bins enc (encList (encBin eb))) :
    ComputableInPolyTime (fun x => scan P (u x) (ω x) (bins x)) enc
      (encProd encUnary (encSilentOption (encProd eb encBits))) := by
  have hp := fst enc (encBin eb)
  have hq := snd enc (encBin eb)
  have ht := query_time P logApprox_time hq.snd'.fst' hq.snd'.snd' (hu.comp hp) (hω.comp hp)
  exact (first_time eb).comp (mapWithInput (f := fun i => answer P (u i) (ω i))
    hb (ht.fst'.prod (hq.fst'.prod ht.snd')))

end Time

theorem first_cons (x : Bool × B × Word) (l : List (Bool × B × Word)) :
    first (x :: l) =
      if x.1 then (1,some x.2) else ((first l).1 + 1,(first l).2) := by
  cases hx : x.1
  · simp only [first,List.findIdx_cons,hx,Bool.false_eq_true,↓reduceIte,List.length_cons,
      List.drop_succ_cons]
    exact Prod.ext (by dsimp; omega) rfl
  · simp [first,List.findIdx_cons,hx]

section Correctness
variable {E D : Type} [Fintype E] [DecidableEq E] (tag : D → B)
    (K : D → Matrix (E × Bool) (E × Bool) ℚ) (z : D → E → ℚ)
    (U : Finset E) {ω : ℚ}

noncomputable def bins (js : List D) : List (Bin B) :=
  js.map fun j => (tag j,shifted (K j),data (z j))

noncomputable def report (r : D × Finset E) := (tag r.1,code r.2)

theorem scan_eq (hω : 0 < ω) (hk : ∀ j, (Optimization.realMatrix (K j)).PosSemidef)
    (js : List D) :
    scan P (code U) ω (bins tag K z js) =
      let out := Midpoint.Program.scanEntropy (Threshold.Entropy.minimize E) U ω K z js
      (out.1,out.2.map (report tag)) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    have h := query_eq P (L := logApprox) (fun _ _ => logApprox_eq) (K j) (hk j) (z j) U hω
    rw [scan,bins,List.map_cons,List.map_cons,first_cons]
    rw [scan,bins] at ih
    simp only [answer,h,ih,Midpoint.Program.scanEntropy,decide_eq_true_eq]
    have lift (c : Prop) [Decidable c] (F : Finset E) (r : ℕ × Option (D × Finset E)) :
        (if c then (1,some (tag j,code F)) else (r.1+1,r.2.map (report tag))) =
          let out := if c then (1,some (j,F)) else (r.1+1,r.2)
          (out.1,out.2.map (report tag)) := by split <;> rfl
    exact lift _ _ _

open Threshold Midpoint Midpoint.Program

theorem threshold_scan_eq [Fintype D] {G : Type} (R : Program (E × Bool) E G D)
    (σ : E → ℝ) (hω : 0 < ω) (x : Chart.K E G D → ℚ)
    (hx : R.Explicit σ U (Chart.decode R σ U (Chart.cast x))) :
    (scan P (code U) ω (bins tag (Entropy.kernel x) (Entropy.score U x) Finset.univ.toList)).2 =
      (Entropy.scan U ω x).map (report tag) := by
  have hk (j : D) : (Optimization.realMatrix (Entropy.kernel x j)).PosSemidef :=
    Entropy.kernel_eq R σ U x j ▸ hx.psd j
  rw [scan_eq P tag _ _ U hω hk]
  rfl

end Correctness
end ThinTrees.RuntimeEntropy
