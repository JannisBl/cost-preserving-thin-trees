module

public import ThinTrees.RuntimeTerminalData

@[expose] public section

/-! # The complete separation and weak minimization loops for explicit SDP data

Scalar rows and the matrix block are given by their affine coefficients.
Use the first violated scalar row, then the first negative quadratic form
in the supplied pivot order. The same machine handles every dimension. -/

namespace ThinTrees.RuntimeTerminal
open RuntimeEllipsoid Midpoint Midpoint.SDP
open Matrix Turing.MultiTapeTM ComputableInPolyTime

variable (M : DenseLP.Machine)

def negative (a : ProgramData) (x : Vec) := a.1.filter fun r => decide (value x r < 0)

def psd (a : ProgramData) (x : Vec) : Answer :=
  let l := RuntimePSD.run M (matrixAt a.2.1 x,a.2.2)
  (l.isEmpty,if l.isEmpty then [] else RuntimeEntropy.outward x.length (witness a.2.1 (l.headD [])))

def separate (a : ProgramData) (x : Vec) : Answer :=
  let l := negative a x
  if l.isEmpty then psd M a x else (false,(l.headD (0,[])).2)

abbrev Query := ProgramData × ℕ × Vec × Vec
abbrev encQuery := encProd encProgram (encProd encUnary (encProd encVec encVec))

def solve (q : Query) :=
  optimize q.2.2.1.length q.2.1 (separate M q.1) q.2.2.1 q.2.2.2

section Time
variable {X : Type} {enc : X ↪ List Bool} {x v : X → Vec} {a : X → ProgramData}
    {r : X → Entry} {p : X → Block}

theorem value_time (hx : ComputableInPolyTime x enc encVec)
    (hr : ComputableInPolyTime r enc encEntry) :
    ComputableInPolyTime (fun i => value (x i) (r i)) enc encRat :=
  rat_sub' hr.fst' (dot_time hr.snd' hx)

theorem matrix_time (hp : ComputableInPolyTime p enc encBlock)
    (hx : ComputableInPolyTime x enc encVec) :
    ComputableInPolyTime (fun i => matrixAt (p i) (x i)) enc encMat := by
  have h := value_time (fst encVec encEntry) (snd encVec encEntry)
  have hv := mapWith h (fst encVec (encList encEntry)) (snd encVec (encList encEntry))
  exact mapWith hv hx hp

theorem witness_time (hp : ComputableInPolyTime p enc encBlock)
    (hv : ComputableInPolyTime v enc encVec) (hx : ComputableInPolyTime x enc encVec) :
    ComputableInPolyTime (fun i => witness (p i) (v i) (x i)) enc encRat :=
  dot_time hv (mul_time (matrix_time hp hx) hv)

theorem psd_time (ha : ComputableInPolyTime a enc encProgram)
    (hx : ComputableInPolyTime x enc encVec) :
    ComputableInPolyTime (fun i => psd M (a i) (x i)) enc encAnswer := by
  have hp := ha.snd'.fst'
  have hl := (RuntimePSD.run_time M).comp ((matrix_time hp hx).prod ha.snd'.snd')
  have hv := (headD [] (encA := encVec)).comp hl
  have h := fst enc encVec
  have hw := witness_time (hp.comp h) (hv.comp h) (snd enc encVec)
  have ho := RuntimeEntropy.outward_time (f := fun i => witness (a i).2.1
    ((RuntimePSD.run M (matrixAt (a i).2.1 (x i),(a i).2.2)).headD [])) hx.length_list' hw
  have he := (listIsEmpty' encVec).comp hl
  exact he.prod (he.ite (const []) ho)

theorem separate_time (ha : ComputableInPolyTime a enc encProgram)
    (hx : ComputableInPolyTime x enc encVec) :
    ComputableInPolyTime (fun i => separate M (a i) (x i)) enc encAnswer := by
  have hv := value_time (hx.comp (fst enc encEntry)) (snd enc encEntry)
  have hl := filterWithInput (test := fun i r => decide (value (x i) r < 0)) ha.fst'
    (rat_lt' hv (const 0))
  have he := (listIsEmpty' encEntry).comp hl
  exact he.ite (psd_time M ha hx) ((const false).prod ((headD (0,[]) (encA := encEntry)).comp hl).snd')

theorem solve_time : Runtime.RunsInPolyTime encQuery encVec (solve M) := by
  have hq := id' (encIn := encQuery)
  have hp := hq.snd'.snd'.fst'
  exact Runtime.runs_iff.mpr (optimize_time (f := fun q : Query => separate M q.1)
    hp.length_list' hq.snd'.fst' hp hq.snd'.snd'.snd'
    (separate_time M (fst encQuery encVec).fst' (snd encQuery encVec)))

end Time

noncomputable section
open Midpoint.SDP.Ellipsoid

variable {V E G D : Type} [DecidableEq V] [dE : DecidableEq E] [Fintype V] [Fintype E]
  (e : Fin (Fintype.card (K V E)) ≃ K V E) (u : V ≃ Fin (Fintype.card V))
  (P : Midpoint.Program V E G D) (σ : E → ℝ) (g : V)

def badRow (x : K V E → ℚ) :=
  Finset.univ.toList.find? fun r => decide (scalar σ r x < 0)

lemma negative_eq (x : K V E → ℚ) :
    (negative (program e u P σ g) (vector e x)).head? =
    (badRow σ x).map (fun r => coefficients e (scalar σ r)) := by
  simp only [negative,program,rows,List.head?_filter,List.find?_map,Function.comp_def,
    scalar_eq,badRow]

lemma oracle_eq (x : K V E → ℚ) :
    oracle P σ g x = match badRow σ x with
      | some r => some (Program.Chart.outward (scalar σ r))
      | none => (RationalPSD.test (matrixQ P σ g x)).map fun v =>
          Program.Chart.outward fun y => v ⬝ᵥ matrixQ P σ g y *ᵥ v := by
  cases Subsingleton.elim dE (Classical.typeDecidableEq E)
  rfl

variable {c ε : ℚ} (hc : (c:ℝ) = P.C) (he : (ε:ℝ) = P.ε)
include hc he

lemma psd_eq (x : K V E → ℚ) :
    psd M (program e u P σ g) (vector e x) =
    report e ((RationalPSD.test (matrixQ P σ g x)).map fun v =>
      Program.Chart.outward fun y => v ⬝ᵥ matrixQ P σ g y *ᵥ v) := by
  have hs : (Optimization.Symmetric.realMatrix (matrixQ P σ g x)).IsHermitian := by
    rw [matrix_cast P σ g c ε hc he]
    exact ground_symmetric _ _
  have hsym : (matrixQ P σ g x).IsHermitian := by
    ext i j
    simpa [Optimization.Symmetric.realMatrix] using hs.apply i j
  have hr := RuntimePSD.test_eq M u _ hsym
  simp only [psd,program,block_eq e u P σ g hc he]
  change RuntimePSD.run M (matrix u.symm (matrixQ P σ g x),_) = _ at hr
  rw [hr]
  cases RationalPSD.test (matrixQ P σ g x) with
  | none => rfl
  | some v =>
    have hv := RuntimeEntropy.outward_eq e
      (witness_eq e u P σ g hc he v)
    rw [vector_length]
    exact Prod.ext rfl hv

theorem separate_eq (x : K V E → ℚ) :
    separate M (program e u P σ g) (vector e x) = report e (oracle P σ g x) := by
  have hn := negative_eq e u P σ g x
  rw [separate,oracle_eq]
  cases h : badRow σ x with
  | none =>
    rw [h,Option.map_none] at hn
    rw [List.head?_eq_none_iff.mp hn]
    exact psd_eq M e u P σ g hc he x
  | some r =>
    rw [h,Option.map_some] at hn
    cases hl : negative (program e u P σ g) (vector e x) with
    | nil => rw [hl] at hn; contradiction
    | cons a l =>
      rw [hl,List.head?_cons,Option.some.injEq] at hn
      rw [hn]
      rfl

theorem solve_eq (b : ℕ) :
    solve M (program e u P σ g,b,vector e (prices P σ),vector e (start σ)) =
      vector e (minimize (oracle P σ g) (prices P σ) b (start σ)) := by
  simp only [solve,vector_length]
  exact optimize_spec e (separate_eq M e u P σ g hc he) b _ _

end
end ThinTrees.RuntimeTerminal
