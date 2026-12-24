module

public import ThinTrees.OptSymmetric

@[expose] public section

/-! # Rational PSD tests at ellipsoid centers

Use symmetric elimination in the same index type as the input. The
finite-type interface fixes a pivot list once, independently of the
matrix. For an explicit enumeration one can use `Symmetric.eliminate`
and `spec` directly.
-/

namespace ThinTrees.RationalPSD
open Matrix Optimization.Symmetric

variable {V : Type*} [Fintype V]

/-- A complete pivot list suffices. The quadratic form in the rejection
case uses the original matrix, after lifting the witness through all pivots. -/
theorem spec [DecidableEq V] (order : List V) (full : ∀ i, i ∈ order)
    (A : Matrix V V ℚ) (h : (realMatrix A).IsHermitian) :
    match eliminate order A with
    | none => (realMatrix A).PosSemidef
    | some v => realVector v ⬝ᵥ (realMatrix A) *ᵥ realVector v < 0 := by
  have hs : A.IsHermitian := by
    ext i j
    simpa [realMatrix, Matrix.map_apply] using h.apply i j
  have ht := eliminate_spec order hs (fun i hi => (hi (full i)).elim)
  cases he : eliminate order A with
  | none =>
    rw [he] at ht
    exact ht
  | some v =>
    rw [he] at ht
    change v ⬝ᵥ A *ᵥ v < 0 at ht
    change realVector v ⬝ᵥ (realMatrix A) *ᵥ realVector v < 0
    rw [← value_cast]
    exact_mod_cast ht

open scoped Classical

noncomputable def test (A : Matrix V V ℚ) : Option (V → ℚ) :=
  eliminate Finset.univ.toList A

theorem accept (A : Matrix V V ℚ) (h : (realMatrix A).IsHermitian)
    (h' : test A = none) : (realMatrix A).PosSemidef := by
  have hs := spec Finset.univ.toList (by simp) A h
  unfold test at h'
  rw [h'] at hs
  exact hs

theorem reject (A : Matrix V V ℚ) (h : (realMatrix A).IsHermitian)
    {v : V → ℚ} (h' : test A = some v) :
    (fun i => (v i : ℝ)) ⬝ᵥ (realMatrix A) *ᵥ (fun i => (v i : ℝ)) < 0 := by
  have hs := spec Finset.univ.toList (by simp) A h
  unfold test at h'
  rw [h'] at hs
  exact hs

end ThinTrees.RationalPSD
