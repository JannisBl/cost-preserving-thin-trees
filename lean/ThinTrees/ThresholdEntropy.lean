module

public import ThinTrees.ThresholdEvaluation
public import ThinTrees.SFMOracles
public import ThinTrees.IntegerSFM

@[expose] public section

/-! # Integer entropy separation at a rational center

Scan the bins with the verified integer minimizer. For the first
certified violation, evaluate the tangent in the original coordinates
using the rational inverse of the principal block. Both computations
read the score vector only on the free set, so no real sign query is
needed.
-/

noncomputable section
namespace ThinTrees.Threshold
open Matrix Midpoint Midpoint.Program Optimization

namespace Entropy

variable {E G D : Type} [DecidableEq E]
    (P : Program (E × Bool) E G D) (σ : E → ℝ) (U : Finset E)

def kernel (x : Chart.K E G D → ℚ) (j : D) :=
  Chart.project (Chart.Kidx j) 1 x

def score (x : Chart.K E G D → ℚ) (j : D) (e : E) : ℚ :=
  if e ∈ U then x (.inr (.inr (.inr (j,.inr e)))) else 0

theorem kernel_eq (x : Chart.K E G D → ℚ) (j : D) :
    (Chart.decode P σ U (Chart.cast x)).K j = realMatrix (kernel x j) := by
  ext i k
  simp [Chart.decode,Chart.cast,Chart.project,kernel,realMatrix,apply_ite (fun q : ℚ => (q:ℝ))]

theorem score_eq (x : Chart.K E G D → ℚ) (j : D) {e : E} (he : e ∈ U) :
    (Chart.decode P σ U (Chart.cast x)).z j e = (score U x j e:ℝ) := by
  simp [Chart.decode,Chart.cast,score,he]

private theorem cast_inv {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℚ) :
    (A⁻¹).map (fun q => (q:ℝ)) = (A.map (fun q => (q:ℝ)))⁻¹ := by
  have ha : A.adjugate.map (fun q => (q:ℝ)) = (A.map (fun q => (q:ℝ))).adjugate :=
    (Rat.castHom ℝ).map_adjugate A
  rw [Matrix.inv_def,Matrix.inv_def,Ring.inverse_eq_inv,Ring.inverse_eq_inv,← ha]
  ext i k
  simp [Matrix.map_apply,Rat.cast_det]

def tangent (x : Chart.K E G D → ℚ) (j : D) (F : Finset E) (y : Chart.K E G D → ℚ) : ℚ :=
  let r := P.endpoints F
  16 * ((1 + (kernel x j).submatrix r r)⁻¹ * (kernel y j).submatrix r r).trace -
    2 * ∑ e ∈ F ∩ U, score U x j e * score U y j e

theorem tangent_eq (x : Chart.K E G D → ℚ) (j : D) (F : Finset E)
    (y : Chart.K E G D → ℚ) :
    (tangent P U x j F y:ℝ) = P.entropyPlane U (Chart.decode P σ U (Chart.cast x)) j F
      (Chart.decode P σ U (Chart.cast y)) := by
  let r := P.endpoints F
  let A := 1 + (kernel x j).submatrix r r
  have hi : A.map (fun q => (q:ℝ)) = 1 + (realMatrix (kernel x j)).submatrix r r := by
    ext i k
    simp [A,realMatrix,Matrix.map_apply,Matrix.one_apply]
    split <;> simp
  have hv (i k) : (A⁻¹ i k:ℝ) = (1 + (realMatrix (kernel x j)).submatrix r r)⁻¹ i k := by
    rw [← hi,← cast_inv]
    rfl
  rw [tangent,entropyPlane,kernel_eq,kernel_eq]
  dsimp only
  push_cast
  congr 2
  · simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
    push_cast
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
      congrArg (fun u => u * _) (hv i k)
  refine Finset.sum_congr rfl fun e he => ?_
  have he' := (Finset.mem_inter.mp he).2
  rw [score_eq P σ U x j he',score_eq P σ U y j he']

variable [Fintype E]

/-- Zeroing the fixed entries changes neither the integer objectives
nor the first bin for which the minimizer certifies a violation. -/
private theorem scan_eq (x : Chart.K E G D → ℚ) (ω : ℚ)
    (minimize : (Finset E → ℤ) → Finset E) {z : D → E → ℚ}
    (hz : ∀ j e, e ∈ U → z j e = score U x j e) (js : List D) :
    scanEntropy minimize U ω (kernel x) z js =
    scanEntropy minimize U ω (kernel x) (score U x) js := by
  have hs (j : D) (h : ℚ) :
      integerScore (kernel x j) (z j) U h = integerScore (kernel x j) (score U x j) U h := by
    funext F
    have he : ∑ e ∈ F ∩ U, z j e ^ 2 = ∑ e ∈ F ∩ U, score U x j e ^ 2 :=
      Finset.sum_congr rfl fun e he => by rw [hz j e (Finset.mem_inter.mp he).2]
    rw [integerScore,integerScore,he]
  induction js with
  | nil => rfl
  | cons j js ih => simp only [scanEntropy,hs,ih]

def minimize (E : Type) [Fintype E] :=
  (EntropySFM.plan MoveSearch.SFM.minimize E).run

def scan [Fintype D] (ω : ℚ) (x : Chart.K E G D → ℚ) :=
  (scanEntropy (minimize E) U ω (kernel x) (score U x) Finset.univ.toList).2

theorem scan_spec [Fintype D] (ω : ℚ) (x : Chart.K E G D → ℚ)
    (hd : P.Data σ) (hω : 0 < ω) (hx : P.Explicit σ U (Chart.decode P σ U (Chart.cast x))) :
    let X := Chart.decode P σ U (Chart.cast x)
    match scan U ω x with
    | none => ∀ j F, -(ω:ℝ) ≤ P.margin U X j F
    | some (j,F) => P.margin U X j F < 0 := by
  intro X
  have hr : RationalBins X := Chart.rational P σ U hd.sign x
  have hrz (j : D) : ∃ z : E → ℚ, X.z j = fun e => (z e:ℝ) := by
    obtain ⟨_,z,_,hz⟩ := hr j
    exact ⟨z,hz⟩
  choose z hz using hrz
  have hm : Minimizer E (minimize E) := EntropySFM.correct MoveSearch.SFM.minimizes E
  let js := (Finset.univ : Finset D).toList
  have hv := (hd.scan_entropy hm hω hx (kernel_eq P σ U x) hz js).2
  rw [scan_eq U x ω (minimize E) (z := z) (by
    intro j e he
    have h := congrFun (hz j) e
    exact_mod_cast h.symm.trans (score_eq P σ U x j he)) js] at hv
  unfold scan
  cases he : (scanEntropy (minimize E) U ω (kernel x) (score U x) js).2 with
  | none =>
    rw [he] at hv
    exact fun j => hv j (by simp [js])
  | some p =>
    obtain ⟨j,F⟩ := p
    rw [he] at hv
    exact hv.2

omit [Fintype E] in
theorem kernel_bits {b : ℕ} {x : Chart.K E G D → ℚ} (hx : ∀ i, Bits b (x i))
    (j : D) (i k : E × Bool) : Bits (b+b+3) (kernel x j i k) := by
  simp only [kernel,Chart.project,Matrix.of_apply]
  split
  · exact (show Bits 0 1 by unfold Bits; decide).mono (Nat.zero_le _)
  exact ((hx _).add (hx _)).div (show Bits 2 2 by unfold Bits; decide)

omit [Fintype E] in
theorem score_bits {b : ℕ} {x : Chart.K E G D → ℚ} (hx : ∀ i, Bits b (x i))
    (j : D) (e : E) : Bits (b+b+3) (score U x j e) := by
  unfold score
  split
  · exact (hx _).mono (by omega)
  exact (show Bits 0 0 by unfold Bits; decide).mono (Nat.zero_le _)

private theorem count_le (ω : ℚ) (x : Chart.K E G D → ℚ) (js : List D) :
    (scanEntropy (minimize E) U ω (kernel x) (score U x) js).1 ≤ js.length := by
  induction js with
  | nil => exact le_rfl
  | cons j js ih =>
    simp only [scanEntropy,List.length_cons]
    split
    · exact Nat.succ_le_succ (Nat.zero_le _)
    exact Nat.succ_le_succ ih

/-- The adaptive plan using bounded rational logarithm evaluations returns
the same first violation as the scan. Its query count includes reevaluating
each minimizer before the stopping decision. -/
theorem bounded_scan [Fintype D] {b : ℕ} {ω : ℚ} {x : Chart.K E G D → ℚ}
    (hω : 0 < ω) (hw : Bits b ω) (hb : ∀ i, Bits b (x i))
    (hx : P.Explicit σ U (Chart.decode P σ U (Chart.cast x))) :
    let Q := entropyPlan (EntropySFM.plan MoveSearch.SFM.minimize E)
      (Finset.univ : Finset D).toList
    let oracle := boundedOracle (b+b+3) (kernel x) (score U x) U ω
    Q.run oracle = scan U ω x ∧ Q.cost oracle ≤
      passQueries (EntropySFM.queries MoveSearch.SFM.queries)
        (Fintype.card D) (Fintype.card E) (b+b+3) := by
  intro Q oracle
  let js := (Finset.univ : Finset D).toList
  let plan := EntropySFM.plan MoveSearch.SFM.minimize E
  have hk := kernel_bits hb
  have hz := score_bits U hb
  have hw' : Bits (b+b+3) ω := hw.mono (by omega)
  have hp (j : D) : (realMatrix (kernel x j)).PosSemidef :=
    kernel_eq P σ U x j ▸ hx.psd j
  have he : oracle = scoreOracle (kernel x) (score U x) U ω := by
    funext ⟨j,F⟩
    have hq := (boundedScore_spec (hk j) (hp j) (hz j) hw' hω U F).2.2.2.2.2.1
    exact congrArg (fun v => v + correction F) hq
  have hl := entropyPlan_spec plan (kernel x) (score U x) U hω js
  rw [he]
  refine ⟨hl.1,?_⟩
  rw [← MoveSearch.Plan.log_length]
  apply le_trans (le_of_eq (congrArg List.length hl.2))
  have ht := EntropySFM.cost MoveSearch.SFM.minimizes MoveSearch.SFM.queries_poly E
  apply le_trans (requests_per_scan ht hk hp hz hw' hω plan.run U js)
  have hjs : js.length = Fintype.card D := by simp [js]
  exact Nat.mul_le_mul_right _ ((count_le U ω x js).trans hjs.le)

end Entropy

variable {E G D : Type} [DecidableEq E] [Fintype E] [Fintype D]
    (P : Program (E × Bool) E G D) (σ : E → ℝ) (U : Finset E)

def entropy (P : Program (E × Bool) E G D) (_σ : E → ℝ) (U : Finset E)
    (ω : ℚ) (x : Chart.K E G D → ℚ) : Option ((Chart.K E G D → ℚ) → ℚ) :=
  (Entropy.scan U ω x).map fun p => Entropy.tangent P U x p.1 p.2

theorem entropy_spec (ω : ℚ) (x : Chart.K E G D → ℚ) (hd : P.Data σ) (hω : 0 < ω)
    (hx : P.Explicit σ U (Chart.decode P σ U (Chart.cast x))) :
    let X := Chart.decode P σ U (Chart.cast x)
    match entropy P σ U ω x with
    | none => ∀ j F, -(ω:ℝ) ≤ P.margin U X j F
    | some a => ∃ F, AffineTest F ∧
        (∀ y, (a y:ℝ) = F (Chart.decode P σ U (Chart.cast y))) ∧
        ∀ Y, P.Feasible σ U Y → F X < F Y := by
  intro X
  have hv := Entropy.scan_spec P σ U ω x hd hω hx
  dsimp only at hv
  unfold entropy
  cases he : Entropy.scan U ω x with
  | none => rw [he] at hv; exact hv
  | some p =>
    obtain ⟨j,F⟩ := p
    rw [he] at hv
    change P.margin U X j F < 0 at hv
    refine ⟨P.entropyPlane U X j F,entropyPlane_affine j F,
      Entropy.tangent_eq P σ U x j F,fun Y hy => ?_⟩
    linarith only [hy.margin j F, entropyPlane_support hx hy.explicit j F, hv]

end ThinTrees.Threshold
