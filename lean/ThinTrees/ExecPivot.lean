module

public import ThinTrees.ExecEntropyCut

@[expose] public section

/-! # Pivot order in the midpoint separation test

A pivot order can change the separating vector. A passing quadratic
test certifies positive semidefiniteness for the generated matrix, so
it also passes the test in the abstract completeness lemma. -/

noncomputable section
namespace ThinTrees.ExecTemplate
open Matrix Midpoint Midpoint.Program
open RuntimeEntropy.ChartOrder (Index)
open Threshold (Row)
open Threshold.Entropy (kernel)
open scoped Classical

variable {E G D : Type} [Fintype E] [DecidableEq E] (e : Index E)
    (P : Program (E × Bool) E G D) (σ : E → ℝ) (U : Finset E)
    (b : ℚ) (x : Chart.K E G D → ℚ)

def semantic (r : Row E G D) (Y : Point (E × Bool) E G D) : ℝ :=
  match r with
  | .psd j => Chart.cast (witness e x j) ⬝ᵥ Y.K j *ᵥ Chart.cast (witness e x j)
  | _ => Threshold.value P σ U b x r Y

omit [Fintype E] in
lemma compatible (j : D) (y : Chart.K E G D → ℚ) :
    (Chart.decode P σ U (Chart.cast y)).K j = Optimization.Symmetric.realMatrix (kernel y j) := by
  exact Threshold.Entropy.kernel_eq P σ U y j

lemma eval_cast (r : Row E G D) (y : Chart.K E G D → ℚ) (h : Threshold.Coeffs P)
    (hs : ∀ i, σ i = 1 ∨ σ i = -1) :
    (eval e P σ U b x r y : ℝ) =
      semantic e P σ U b x r (Chart.decode P σ U (Chart.cast y)) := by
  have hr := Threshold.ratValue_cast P σ U b x r y h hs
  cases r with
  | psd j =>
    rw [semantic,eval,compatible]
    exact Optimization.Symmetric.value_cast (kernel y j) (witness e x j)
  | _ => exact hr

lemma semantic_affine (r : Row E G D) : AffineTest (semantic e P σ U b x r) := by
  have hr := Threshold.value_affine P σ U b x r
  cases r with
  | psd j =>
    intro Y Z a c _
    simp [semantic,mix,Matrix.add_mulVec,Matrix.smul_mulVec,dotProduct_add,dotProduct_smul]
  | _ => exact hr

lemma valid (r : Row E G D) (Y : Point (E × Bool) E G D)
    (hy : P.Feasible σ U Y) (hb : b ≤ P.objective Y.N Y.s) :
    0 ≤ semantic e P σ U b x r Y := by
  have hr := Threshold.value_valid P σ U b x r Y hy hb
  cases r with
  | psd j =>
    simpa only [semantic,star_trivial] using
      (hy.psd j).dotProduct_mulVec_nonneg (Chart.cast (witness e x j))
  | _ => exact hr

lemma accepts (j : D) (h : 0 ≤ semantic e P σ U b x (.psd j)
    (Chart.decode P σ U (Chart.cast x))) :
    ((Chart.decode P σ U (Chart.cast x)).K j).PosSemidef := by
  have hs := (Chart.slice P σ U (Chart.cast x)).K_symm j
  rw [compatible] at hs ⊢
  have ht := RationalPSD.spec (List.ofFn (vertex e).symm)
    (fun i => List.mem_ofFn.mpr ⟨_,(vertex e).symm_apply_apply i⟩) (kernel x j) hs
  cases hv : Optimization.Symmetric.eliminate (List.ofFn (vertex e).symm) (kernel x j) with
  | none => rw [hv] at ht; exact ht
  | some v =>
    rw [hv] at ht
    rw [semantic,compatible,witness,hv,Option.getD_some] at h
    exact (not_lt_of_ge h ht).elim

theorem complete (h : ∀ r, 0 ≤ semantic e P σ U b x r
    (Chart.decode P σ U (Chart.cast x))) :
    let X := Chart.decode P σ U (Chart.cast x)
    P.Explicit σ U X ∧ b ≤ P.objective X.N X.s := by
  apply Threshold.complete
  intro r
  have hr := h r
  cases r with
  | psd j =>
    simpa only [Threshold.value,star_trivial] using (accepts e P σ U b x j hr).dotProduct_mulVec_nonneg
      (Chart.cast (Threshold.witness x j))
  | _ => exact hr

end ThinTrees.ExecTemplate
