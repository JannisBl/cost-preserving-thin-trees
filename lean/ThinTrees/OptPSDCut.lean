module

public import ThinTrees.OptSymmetric
public import ThinTrees.OptOracle

@[expose] public section

/-!
# Rational PSD cuts in Lemma 3.6

The symmetric elimination test precedes the determinant oracle. The first
matrix that fails the test gives a central cut, independently of the
threshold. If all tests pass then each matrix is positive semidefinite,
as required by the integer entropy queries.
-/

namespace ThinTrees.Midpoint.Program

open Optimization.Symmetric

variable {V E G B : Type*} [Fintype V] [DecidableEq V]

/-- Test the bins in the supplied order and stop at the first witness. -/
def firstNegative (order : List V) (K : B → Matrix V V ℚ) : List B → Option (B × (V → ℚ))
  | [] => none
  | j :: js =>
    match eliminate order (K j) with
    | some v => some (j, v)
    | none => firstNegative order K js

noncomputable section

def psdPlane (j : B) (v : V → ℚ) (Y : Point V E G B) : ℝ :=
  plane v (Y.K j)

omit [DecidableEq V] in
theorem psdPlane_affine (j : B) (v : V → ℚ) :
    AffineTest (psdPlane (G := G) (E := E) j v) := by
  intro Y Z a b _
  change plane v (a • Y.K j + b • Z.K j) = a * plane v (Y.K j) + b * plane v (Z.K j)
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

variable [Fintype E] [DecidableEq E]
  {P : Program V E G B} {σ : E → ℝ} {U : Finset E} {β : ℝ} {X : Point V E G B}

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem Slice.symmetric_cast (hs : P.Slice σ U X) (j : B) {K : Matrix V V ℚ}
    (hK : X.K j = realMatrix K) : K.IsSymm := by
  have h := hs.K_symm j
  rw [hK] at h
  ext i k
  simpa [realMatrix, Matrix.map_apply] using h.apply i k

omit [DecidableEq V] [Fintype E] in
theorem psdPlane_nonneg (j : B) (v : V → ℚ) {Y : Point V E G B}
    (hy : P.Feasible σ U Y) : 0 ≤ psdPlane j v Y :=
  plane_nonneg v (hy.psd j)

omit [Fintype E] in
theorem rational_psd_plane {order : List V} (hl : ∀ i, i ∈ order) (hs : P.Slice σ U X)
    (j : B) {K : Matrix V V ℚ} (hK : X.K j = realMatrix K)
    (hn : ¬(X.K j).PosSemidef) :
    ∃ v : V → ℚ, eliminate order K = some v ∧
      AffineTest (psdPlane (G := G) (E := E) j v) ∧ psdPlane j v X < 0 ∧
      ∀ Y, P.Feasible σ U Y → 0 ≤ psdPlane j v Y := by
  rw [hK] at hn
  obtain ⟨v, he, -, hv⟩ := exists_negative hl (hs.symmetric_cast j hK) hn
  exact ⟨v, he, psdPlane_affine j v, by rwa [psdPlane, hK], fun _ => psdPlane_nonneg j v⟩

theorem rational_psd_cut {order : List V} (hl : ∀ i, i ∈ order) (hs : P.Slice σ U X)
    (j : B) {K : Matrix V V ℚ} (hK : X.K j = realMatrix K)
    (hn : ¬(X.K j).PosSemidef) : P.Cut σ U β X := by
  obtain ⟨v, -, ha, hv, hvalid⟩ := rational_psd_plane hl hs j hK hn
  exact ⟨psdPlane j v, ha, fun Y hy _ => hv.trans_le (hvalid Y hy)⟩

theorem RationalBins.psd_cut {P' : Program (E × Bool) E G B} {X' : Point (E × Bool) E G B}
    (hr : RationalBins X') (hs : P'.Slice σ U X') (j : B)
    (hn : ¬(X'.K j).PosSemidef) : P'.Cut σ U β X' := by
  obtain ⟨K, -, hK, -⟩ := hr j
  exact rational_psd_cut (order := Finset.univ.toList) (by simp) hs j (K := K) hK hn

omit [Fintype E] [DecidableEq E] in
theorem firstNegative_spec {order : List V} (hl : ∀ i, i ∈ order)
    (hs : P.Slice σ U X) {K : B → Matrix V V ℚ}
    (hK : ∀ j, X.K j = realMatrix (K j)) (js : List B) :
    match firstNegative order K js with
    | none => ∀ j ∈ js, (X.K j).PosSemidef
    | some (j,v) => j ∈ js ∧ eliminate order (K j) = some v ∧ psdPlane j v X < 0 := by
  induction js with
  | nil => simp [firstNegative]
  | cons j js ih =>
    have hm := none_iff hl (hs.symmetric_cast j (hK j))
    rw [firstNegative]
    cases he : eliminate order (K j) with
    | none =>
      have hp : (X.K j).PosSemidef := by rw [hK]; exact hm.mp he
      cases he' : firstNegative order K js with
      | none =>
        rw [he'] at ih
        change ∀ k ∈ j :: js, (X.K k).PosSemidef
        exact List.forall_mem_cons.mpr ⟨hp, ih⟩
      | some p =>
        obtain ⟨k,v⟩ := p
        rw [he'] at ih
        exact ⟨List.mem_cons_of_mem _ ih.1, ih.2⟩
    | some v =>
      have hn : ¬(realMatrix (K j)).PosSemidef := mt hm.mpr (by simp [he])
      obtain ⟨w, hw, -, hw'⟩ := exists_negative hl (hs.symmetric_cast j (hK j)) hn
      rw [he] at hw
      cases Option.some.inj hw
      exact ⟨List.mem_cons_self, he, by rwa [psdPlane, hK]⟩

/-- A complete pass through the rational PSD tests yields either the
hypotheses for the determinant stage or the actual central cut. -/
theorem firstNegative_cut {order : List V} (hl : ∀ i, i ∈ order)
    (hs : P.Slice σ U X) {K : B → Matrix V V ℚ}
    (hK : ∀ j, X.K j = realMatrix (K j)) {js : List B} (hb : ∀ j, j ∈ js) :
    match firstNegative order K js with
    | none => ∀ j, (X.K j).PosSemidef
    | some (j,v) =>
      (AffineTest (psdPlane (E := E) (G := G) j v) ∧
        ∀ Y, P.Feasible σ U Y → psdPlane j v X < psdPlane j v Y) ∧ P.Cut σ U β X := by
  have hp := firstNegative_spec hl hs hK js
  cases he : firstNegative order K js with
  | none =>
    rw [he] at hp
    exact fun j => hp j (hb j)
  | some p =>
    obtain ⟨j,v⟩ := p
    rw [he] at hp
    have hlt (Y) (hy : P.Feasible σ U Y) : psdPlane j v X < psdPlane j v Y :=
      hp.2.2.trans_le (psdPlane_nonneg j v hy)
    exact ⟨⟨psdPlane_affine j v, hlt⟩, psdPlane j v, psdPlane_affine j v,
      fun Y hy _ => hlt Y hy⟩

end
end ThinTrees.Midpoint.Program
