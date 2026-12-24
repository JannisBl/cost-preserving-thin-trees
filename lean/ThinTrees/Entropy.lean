module

public import Mathlib

@[expose] public section

/-!
# Entropy in the midpoint lemma

The matrix index type is the set of positions belonging to the selected
symbols in a single bin. It may be empty. All results here hold for each such
subset separately, as required in the entropy constraints of Section 3.
-/

noncomputable section
namespace ThinTrees

open Matrix
open scoped MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Summing the scalar logarithm bound over the positive eigenvalues. -/
theorem logdet_le_trace_sub_card {X : Matrix ι ι ℝ} (hX : X.PosDef) :
    Real.log X.det ≤ X.trace - Fintype.card ι := by
  rw [hX.isHermitian.det_eq_prod_eigenvalues, hX.isHermitian.trace_eq_sum_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [Real.log_prod (fun i _ => (hX.eigenvalues_pos i).ne')]
  simpa only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
        Real.log_le_sub_one_of_pos (hX.eigenvalues_pos i))

private theorem contraction_logdet {W : Matrix ι ι ℝ}
    (hp : (1 + W).PosDef) (hm : (1 - W).PosDef) :
    Real.log (1 + W).det + Real.log (1 - W).det ≤ - (W ^ 2).trace := by
  have hcomm : Commute (1 + W) (1 - W) := by
    change (1 + W) * (1 - W) = (1 - W) * (1 + W)
    noncomm_ring
  have hpd : ((1 + W) * (1 - W)).PosDef := by
    have hnn := hcomm.mul_nonneg hp.posSemidef.nonneg hm.posSemidef.nonneg
    exact (Matrix.nonneg_iff_posSemidef.mp hnn).posDef_iff_isUnit.mpr
      (hp.isUnit.mul hm.isUnit)
  have h := logdet_le_trace_sub_card hpd
  rw [← Real.log_mul hp.det_pos.ne' hm.det_pos.ne', ← Matrix.det_mul]
  have heq : (1 + W) * (1 - W) = 1 - W ^ 2 := by noncomm_ring
  refine h.trans ?_
  rw [heq, Matrix.trace_sub, Matrix.trace_one]
  linarith

/-- The Frobenius norm squared of a real symmetric matrix equals the trace
of its square. -/
private theorem trace_sq_eq_sum {W : Matrix ι ι ℝ} (hw : W.IsHermitian) :
    (W ^ 2).trace = ∑ i, ∑ j, W i j ^ 2 := by
  rw [sq, Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  have hij : W j i = W i j := by simpa using hw.apply i j
  rw [hij, sq]

/-- Apply Cauchy--Schwarz twice to an entry of the unnormalized difference.
Both outer factors have squared row and column norm two. -/
private theorem entry_le_four_trace {R W : Matrix ι ι ℝ}
    (hr : R.IsHermitian) (hw : W.IsHermitian) (hd : ∀ i, (R * R) i i = 2)
    (i j : ι) : ((R * W * R) i j) ^ 2 ≤ 4 * (W ^ 2).trace := by
  have hrow (k : ι) : ∑ l, R k l ^ 2 = 2 := by
    rw [← hd k, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro l _
    have hkl : R l k = R k l := by simpa using hr.apply k l
    rw [hkl, sq]
  have hcol : ∑ l, R l j ^ 2 = 2 := by
    rw [← hd j, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro l _
    have hlj : R j l = R l j := by simpa using hr.apply l j
    rw [hlj, sq]
  have hsum : ∑ k, (W * R) k j ^ 2 ≤ (W ^ 2).trace * 2 := by
    rw [trace_sq_eq_sum hw, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k _
    rw [Matrix.mul_apply]
    simpa only [hcol] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (W k) (fun l => R l j)
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (R i) (fun k => (W * R) k j)
  rw [hrow] at h
  linarith

/-- The log determinant of a sandwich by a square root of `H`. -/
private theorem logdet_sandwich {R X : Matrix ι ι ℝ}
    (hr : R.PosDef) (hx : X.PosDef) :
    Real.log (R * X * R).det = Real.log (R * R).det + Real.log X.det := by
  simp only [Matrix.det_mul, Real.log_mul (mul_ne_zero hr.det_pos.ne' hx.det_pos.ne')
    hr.det_pos.ne', Real.log_mul hr.det_pos.ne' hx.det_pos.ne',
    Real.log_mul hr.det_pos.ne' hr.det_pos.ne']
  ring

/-- Log determinant gap at a midpoint with diagonal two. The first conclusion
is also needed when the selected subset of symbols is empty. -/
theorem logdet_gap {H D : Matrix ι ι ℝ} (hH : H.PosDef) (hD : D.IsHermitian)
    (hp : (H + D).PosDef) (hm : (H - D).PosDef) (hd : ∀ i, H i i = 2) :
    let gap := Real.log H.det - (Real.log (H + D).det + Real.log (H - D).det) / 2
    0 ≤ gap ∧ ∀ i j, D i j ^ 2 / 8 ≤ gap := by
  let R := CFC.sqrt H
  have hr : R.PosDef := Matrix.isStrictlyPositive_iff_posDef.mp
    (IsStrictlyPositive.sqrt H hH.isStrictlyPositive)
  have hr2 : R * R = H := by
    rw [← sq]
    exact CFC.sq_sqrt H hH.posSemidef.nonneg
  have hu : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det _).mp hr.isUnit
  let W := R⁻¹ * D * R⁻¹
  have hw : W.IsHermitian := by
    unfold W
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hr.inv.isHermitian.eq, hD.eq, Matrix.mul_assoc]
  have hW : R * W * R = D := by
    unfold W
    rw [← Matrix.mul_assoc R, ← Matrix.mul_assoc R, Matrix.mul_nonsing_inv R hu,
      one_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul R hu, mul_one]
  have hp' : R * (1 + W) * R = H + D := by
    rw [mul_add, add_mul, mul_one, hr2, hW]
  have hm' : R * (1 - W) * R = H - D := by
    rw [mul_sub, sub_mul, mul_one, hr2, hW]
  have hpw : (1 + W).PosDef := by
    apply hr.isUnit.posDef_star_right_conjugate_iff.mp
    rwa [Matrix.star_eq_conjTranspose, hr.isHermitian.eq, hp']
  have hmw : (1 - W).PosDef := by
    apply hr.isUnit.posDef_star_right_conjugate_iff.mp
    rwa [Matrix.star_eq_conjTranspose, hr.isHermitian.eq, hm']
  have hlog : (W ^ 2).trace / 2 ≤
      Real.log H.det - (Real.log (H + D).det + Real.log (H - D).det) / 2 := by
    rw [← hp', ← hm', logdet_sandwich hr hpw, logdet_sandwich hr hmw, hr2]
    linarith only [contraction_logdet hpw hmw]
  constructor
  · refine le_trans ?_ hlog
    rw [trace_sq_eq_sum hw]
    positivity
  · intro i j
    refine le_trans ?_ hlog
    have he := entry_le_four_trace hr.isHermitian hw (by rwa [hr2]) i j
    rw [hW] at he
    linarith only [he]

/-- The version for the two child correlation matrices on the positions of
a subset of symbols. -/
theorem correlation_logdet_gap {A B : Matrix ι ι ℝ}
    (ha : A.PosSemidef) (hb : B.PosSemidef)
    (da : ∀ i, A i i = 1) (db : ∀ i, B i i = 1) :
    let gap := Real.log (1 + (1 / 2 : ℝ) • (A + B)).det -
      (Real.log (1 + A).det + Real.log (1 + B).det) / 2
    0 ≤ gap ∧ ∀ i j, ((A i j - B i j) / 2) ^ 2 / 8 ≤ gap := by
  let H := 1 + (1 / 2 : ℝ) • (A + B)
  let D := (1 / 2 : ℝ) • (A - B)
  have hH : H.PosDef := PosDef.one.add_posSemidef ((ha.add hb).smul (by norm_num))
  have hD : D.IsHermitian := by
    unfold D
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      ha.isHermitian.eq, hb.isHermitian.eq, star_trivial]
  have hd (i : ι) : H i i = 2 := by
    norm_num [H, Matrix.add_apply, Matrix.smul_apply, da, db]
  have hp : H + D = 1 + A := by
    unfold H D
    module
  have hm : H - D = 1 + B := by
    unfold H D
    module
  have h := logdet_gap hH hD (by rw [hp]; exact PosDef.one.add_posSemidef ha)
    (by rw [hm]; exact PosDef.one.add_posSemidef hb) hd
  dsimp only at h ⊢
  rw [hp, hm] at h
  refine ⟨h.1, fun i j => ?_⟩
  convert h.2 i j using 2
  simp only [D, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply]
  ring

section Averaging

variable {E : Type*} [DecidableEq E]

/-- Jensen's inequality for the old free entries and a common allowance for
the at most two additional squares. -/
private theorem sum_sq_midpoint (U V : Finset E) (hd : Disjoint U V)
    (hv : V.card ≤ 2) (x y : E → ℝ) (budget : ℝ) (h0 : 0 ≤ budget)
    (hn : ∀ e ∈ V, ((x e + y e) / 2) ^ 2 ≤ budget) :
    ∑ e ∈ U ∪ V, ((x e + y e) / 2) ^ 2 ≤
      ((∑ e ∈ U, x e ^ 2) + ∑ e ∈ U, y e ^ 2) / 2 + 2 * budget := by
  rw [Finset.sum_union hd]
  apply add_le_add
  · rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_le_sum fun e _ => by nlinarith [sq_nonneg (x e - y e)]
  · calc
      _ ≤ ∑ _e ∈ V, budget := Finset.sum_le_sum hn
      _ = (V.card : ℝ) * budget := by simp
      _ ≤ 2 * budget := mul_le_mul_of_nonneg_right (by exact_mod_cast hv) h0

/-- Signs prescribed at the two children of a move are opposite on each
newly free symbol. -/
def OppositeSigns (x y a b : ℝ) : Prop :=
  (x = a ∧ y = -b) ∨ (x = -a ∧ y = b)

theorem OppositeSigns.sq_midpoint {x y a b : ℝ} (h : OppositeSigns x y a b) :
    ((x + y) / 2) ^ 2 = ((a - b) / 2) ^ 2 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring

/-- The Bessel inequality at each grid point. For one symbol either choice
is possible, and for two symbols the proof uses only the per-symbol reversal
of signs. -/
theorem bessel_midpoint (U V : Finset E) (hd : Disjoint U V) (hv : V.card ≤ 2)
    (r₁ r₂ : E → ℝ) (u₁ u₂ c₁ c₂ A : ℝ)
    (hs : ∀ e ∈ V, OppositeSigns (r₁ e) (r₂ e) u₁ u₂)
    (ha : u₁ ^ 2 + (∑ e ∈ U, r₁ e ^ 2) / 2 ≤ 2 * A * c₁)
    (hb : u₂ ^ 2 + (∑ e ∈ U, r₂ e ^ 2) / 2 ≤ 2 * A * c₂) :
    ((u₁ + u₂) / 2) ^ 2 + (∑ e ∈ U ∪ V, ((r₁ e + r₂ e) / 2) ^ 2) / 2 ≤
      2 * A * ((c₁ + c₂) / 2) := by
  have h := sum_sq_midpoint U V hd hv r₁ r₂ _ (sq_nonneg ((u₁ - u₂) / 2))
    (fun e he => (hs e he).sq_midpoint.le)
  linarith only [ha, hb, h]

/-- Entropy constraint for a single selected subset and bin, with `U` the old
free symbols in that subset and `V` the newly free ones in it. The restricted
correlation matrices `K₁` and `K₂` are indexed by the endpoint positions of
the selected symbols, and `a`, `b` return the positions of each symbol.
The bound remains valid for the empty subset. -/
theorem entropy_midpoint {K₁ K₂ : Matrix ι ι ℝ}
    (h₁ : K₁.PosSemidef) (h₂ : K₂.PosSemidef)
    (d₁ : ∀ i, K₁ i i = 1) (d₂ : ∀ i, K₂ i i = 1)
    (U V : Finset E) (hd : Disjoint U V) (hv : V.card ≤ 2)
    (z₁ z₂ : E → ℝ) (a b : V → ι)
    (hs : ∀ e : V, OppositeSigns (z₁ e) (z₂ e)
      (1 - K₁ (a e) (b e)) (1 - K₂ (a e) (b e)))
    (ha : ∑ e ∈ U, z₁ e ^ 2 ≤ 16 * Real.log (1 + K₁).det)
    (hb : ∑ e ∈ U, z₂ e ^ 2 ≤ 16 * Real.log (1 + K₂).det) :
    ∑ e ∈ U ∪ V, ((z₁ e + z₂ e) / 2) ^ 2 ≤
      16 * Real.log (1 + (1 / 2 : ℝ) • (K₁ + K₂)).det := by
  let gap := Real.log (1 + (1 / 2 : ℝ) • (K₁ + K₂)).det -
    (Real.log (1 + K₁).det + Real.log (1 + K₂).det) / 2
  obtain ⟨h0, hgap⟩ := correlation_logdet_gap h₁ h₂ d₁ d₂
  have he (e : E) (he : e ∈ V) : ((z₁ e + z₂ e) / 2) ^ 2 ≤ 8 * gap := by
    rw [(hs ⟨e, he⟩).sq_midpoint]
    unfold gap
    linarith only [hgap (a ⟨e, he⟩) (b ⟨e, he⟩)]
  have h := sum_sq_midpoint U V hd hv z₁ z₂ (8 * gap) (mul_nonneg (by norm_num) h0) he
  unfold gap at h
  linarith only [ha, hb, h]

end Averaging
end ThinTrees
