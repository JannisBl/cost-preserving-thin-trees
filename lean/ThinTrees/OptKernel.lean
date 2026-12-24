module

public import ThinTrees.OptData
public import ThinTrees.Perturb
public import ThinTrees.OptGradient

@[expose] public section

/-! # Correlation matrices and determinant slacks on the interior ball -/

noncomputable section
namespace ThinTrees.Midpoint.Program

open Matrix

section MatrixFacts

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}

omit [Fintype ι] in
private theorem one_add_sum_le {f : ι → ℝ} (h : ∀ i, 0 ≤ f i) (s : Finset ι) :
    1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hs := Finset.sum_nonneg (s := s) (fun i _ => h i)
    nlinarith only [ih, mul_nonneg (h a) hs, mul_le_mul_of_nonneg_left ih (h a)]

/-- The trace bound supplies slack for every nonempty restriction at the center. -/
theorem entropy_slack (h : A.PosSemidef) (hd : ∀ i, A i i = 1) [Nonempty ι] :
    8 ≤ 16 * Real.log (1 + A).det := by
  have he : (1 + A).det = ∏ i, (1 + h.1.eigenvalues i) := by
    conv_lhs =>
      rw [h.1.spectral_theorem, ← map_one (Unitary.conjStarAlgAut ℝ _ h.1.eigenvectorUnitary),
        ← map_add, Unitary.conjStarAlgAut_apply, det_mul_comm, ← Matrix.mul_assoc]
    simp only [Unitary.coe_star_mul_self, Matrix.one_mul]
    rw [← Matrix.diagonal_one, Matrix.diagonal_add, Matrix.det_diagonal]
    simp
  have ht : 1 ≤ A.trace := by
    simp [Matrix.trace, Matrix.diag_apply, hd]
    exact Fintype.card_pos
  have hd' : 2 ≤ (1 + A).det := by
    rw [he]
    apply le_trans _ (one_add_sum_le h.eigenvalues_nonneg Finset.univ)
    rw [h.1.trace_eq_sum_eigenvalues] at ht
    exact (show (2:ℝ) ≤ 1 + 1 by norm_num).trans (add_le_add_right ht 1)
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hd'
  have h₂ := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at h₂
  linarith

/-- Each bin keeps a strictly positive spectral margin. -/
theorem perturb_pd {ρ l : ℝ} (hl : 0 < l) (hu : l ≤ 1) (hρ : 0 ≤ ρ)
    (hr : ρ ≤ l / (4 * Fintype.card ι + 4))
    (hs : A.IsHermitian)
    (h : ∀ i j, |A i j - (l • (1 : Matrix ι ι ℝ) + (1 - l) •
        vecMulVec (fun _ : ι => (1:ℝ)) (star (fun _ : ι => 1)) : Matrix ι ι ℝ) i j| ≤ ρ) : A.PosDef := by
  let J : Matrix ι ι ℝ := (1 - l) • vecMulVec (fun _ : ι => (1:ℝ)) (star (fun _ => 1))
  let L := l • (1 : Matrix ι ι ℝ) + J
  have hj : J.PosSemidef := (posSemidef_vecMulVec_self_star _).smul (sub_nonneg.mpr hu)
  rw [le_div_iff₀ (by positivity)] at hr
  have hsmall : ρ * Fintype.card ι < l := by linarith
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨hs, fun v hv => ?_⟩
  have hvv := (Matrix.PosDef.one (R := ℝ)).dotProduct_mulVec_pos hv
  have hp := perturbed_form (A := A - L) hρ h v
  have hn := hj.dotProduct_mulVec_nonneg v
  simp only [star_trivial, L, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul] at hp hvv hn ⊢
  linarith only [hn, (abs_le.mp hp).1, mul_lt_mul_of_pos_right hsmall hvv]

end MatrixFacts

variable {E G B : Type*} [DecidableEq E] [Fintype E] [Fintype B]
  {P : Program (E × Bool) E G B} {σ : E → ℝ} {U : Finset E}
  {X : Point (E × Bool) E G B}

theorem Data.ball_pd (h : P.Data σ) (hs : P.Slice σ U X)
    (hc : Close (P.center σ U) X P.radius) (b : B) : (X.K b).PosDef :=
  perturb_pd (h.lam_pos b) (by linarith [(lam_le (P' := P) b).1]) h.radius_pos.le
    (radius_bin b) (hs.K_symm b) (hc.K b)

omit [DecidableEq E] in
theorem Data.free_sq (h : P.Data σ) {f : E → ℝ} {F : Finset E}
    (hf : ∀ e ∈ F, |f e| ≤ P.radius) : ∑ e ∈ F, f e ^ 2 ≤ 1 / 1000 := by
  calc
    _ ≤ ∑ _ ∈ F, P.radius := by
      refine Finset.sum_le_sum fun e he => ?_
      have hu := hf e he
      have hs := (radius_small (P' := P)).1
      nlinarith only [sq_abs (f e), mul_self_le_mul_self (abs_nonneg _) hu, hs, h.radius_pos]
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ _))
        h.radius_pos.le).trans (radius_small (P' := P)).2

theorem Data.ball_entropy (h : P.Data σ) (hs : P.Slice σ U X)
    (hc : Close (P.center σ U) X P.radius) (b : B) {F : Finset E} (hf : F.Nonempty) :
    ∑ e ∈ F ∩ U, X.z b e ^ 2 + 1 ≤
      16 * Real.log (1 + (X.K b).submatrix (P.endpoints F) (P.endpoints F)).det := by
  have ht : Nonempty ↥F := hf.to_subtype
  let i := P.endpoints F
  let Y := P.center σ U
  have hY : Close Y Y P.radius := by
    constructor <;> intros <;> simpa using h.radius_pos.le
  have hB := (h.ball_pd (h.center_slice U) hY b).posSemidef.submatrix i
  have he := entropy_slack hB (fun _ => (h.center_slice U).K_diag _ _)
  have hv := Optimization.logdet_variation ((h.ball_pd hs hc b).posSemidef.submatrix i)
    hB h.radius_pos.le (fun _ _ => hc.K b _ _)
  let k := (Fintype.card (↥F × Bool) : ℝ)
  let d := (1 + Fintype.card (E × Bool) + 2 * Fintype.card E : ℝ)
  have hd : 0 < d := by unfold d; positivity
  have hk : k ≤ d := by
    have hf' : (F.card:ℝ) ≤ Fintype.card E := by exact_mod_cast Finset.card_le_univ F
    simp [k,d]
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card E)]
  have hρ : P.radius ≤ 1 / (1000*d^2) := by
    classical
    exact Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have hk' : k ≤ k^2 := by
    unfold k
    exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) (Fintype.card (↥F × Bool))
  have hb : P.radius/2*(k+k^2) ≤ 1/1000 := by
    have h₂ := pow_le_pow_left₀ (show 0 ≤ k by unfold k; positivity) hk 2
    have h₃ := (le_div_iff₀ (by positivity : 0 < 1000*d^2)).mp hρ
    nlinarith only [h₃, mul_le_mul_of_nonneg_left hk' h.radius_pos.le,
      mul_le_mul_of_nonneg_left h₂ h.radius_pos.le]
  unfold k at hb
  unfold i at he hv
  have hq : ∑ e ∈ F ∩ U, X.z b e ^ 2 ≤ 1 / 1000 := by
    apply h.free_sq
    intro e he
    simpa [center, (Finset.mem_inter.mp he).2] using hc.z b e
  linarith only [he, hq, hv, hb]

end ThinTrees.Midpoint.Program
