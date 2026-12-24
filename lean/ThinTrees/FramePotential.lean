module

public import ThinTrees.FrameTree

@[expose] public section

/-!
# Lemma 2.2, determinant potential of an edge-disjoint packing
-/

noncomputable section
namespace ThinTrees.Frame
open Matrix Finset
open scoped Classical MatrixOrder

variable {n m b : ℕ} {G : Graph (n + 1) m}

/-- The fibres of the ownership map are the given disjoint trees. -/
def Packed (G : Graph (n + 1) m) (b : ℕ) : Prop :=
  ∃ owner : Fin m → Fin b, ∀ i, (univ.filter fun e ↦ owner e = i) ∈ G.trees

def S (G : Graph (n + 1) m) (w : EdgeVec m) := form (edge G ℝ) w univ

def leverage (G : Graph (n + 1) m) (w : EdgeVec m) (e : Fin m) : ℝ :=
  w e * (edge G ℝ e ⬝ᵥ (S G w)⁻¹ *ᵥ edge G ℝ e)

def potential (G : Graph (n + 1) m) (b : ℕ) (w : EdgeVec m) : ℝ :=
  Real.log (S G w).det - (∑ e, Real.log (w e)) / b

def stepSize (b : ℕ) : ℝ := 1 / (4 * (b : ℝ)^2)
def threshold (b : ℕ) : ℝ := (1 + 1 / (b : ℝ)) / b
def rescale (b : ℕ) (w : EdgeVec m) (e : Fin m) : EdgeVec m :=
  Function.update w e ((1 - stepSize b) * w e)

variable {w : EdgeVec m}

lemma tree_product_le (hw : ∀ e, 0 < w e) {T : Finset (Fin m)} (hT : T ∈ G.trees) :
    ∏ e ∈ T, w e ≤ (S G w).det := by
  rw [S, det_tree_sum]
  exact single_le_sum (f := fun U ↦ ∏ e ∈ U, w e)
    (fun _ _ ↦ prod_nonneg fun e _ ↦ (hw e).le) (mem_filter.mpr ⟨mem_univ _, hT⟩)

lemma positive (h : Packed G b) (hb : 1 ≤ b) (hw : ∀ e, 0 < w e) :
    (S G w).PosDef := by
  have hps : (S G w).PosSemidef := by
    rw [← nonneg_iff_posSemidef]
    unfold S form
    apply Finset.sum_nonneg
    intro e _
    have hps : (vecMulVec (edge G ℝ e) (edge G ℝ e)).PosSemidef := by
      simpa using posSemidef_vecMulVec_self_star (edge G ℝ e)
    exact (hps.smul (hw e).le).nonneg
  obtain ⟨_, hT⟩ := h
  refine hps.posDef_iff_det_ne_zero.mpr (ne_of_gt ?_)
  exact lt_of_lt_of_le (prod_pos fun e _ ↦ hw e) (tree_product_le hw (hT ⟨0, hb⟩))

lemma potential_nonneg (h : Packed G b) (hb : 1 ≤ b) (hw : ∀ e, 0 < w e) :
    0 ≤ potential G b w := by
  obtain ⟨f, hf⟩ := h
  have hb' : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b from hb)
  rw [potential, sub_nonneg, div_le_iff₀ hb', ← Finset.sum_fiberwise univ f]
  have hh (i : Fin b) : ∑ e with f e = i, Real.log (w e) ≤ Real.log (S G w).det := by
    rw [← Real.log_prod (fun e _ ↦ (hw e).ne')]
    exact Real.log_le_log (prod_pos fun e _ ↦ hw e) (tree_product_le hw (hf i))
  simpa [mul_comm] using sum_le_sum (s := univ) (fun i _ ↦ hh i)

lemma potential_initial (h : Packed G b) (hb : 1 ≤ b) : potential G b 1 ≤ m := by
  have hp := (positive h hb (w := 1) (by simp)).det_pos
  have hd : (S G 1).det ≤ (2:ℝ) ^ m := by
    rw [S, det_tree_sum]
    have hc := card_filter_le (univ : Finset (Finset (Fin m))) (fun T ↦ T ∈ G.trees)
    rw [card_univ, Fintype.card_finset, Fintype.card_fin] at hc
    simp only [Pi.one_apply, prod_const_one, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hc
  simp only [potential, Pi.one_apply, Real.log_one, sum_const_zero, zero_div, sub_zero]
  refine (Real.log_le_log hp hd).trans ?_
  rw [Real.log_pow]
  exact mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])

lemma step_bounds (hb : 1 ≤ b) : 0 < stepSize b ∧ stepSize b ≤ 1/4 := by
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  unfold stepSize
  constructor
  · positivity
  · exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)

lemma rescale_positive (hb : 1 ≤ b) (hw : ∀ e, 0 < w e) (e f : Fin m) :
    0 < rescale b w e f := by
  unfold rescale
  by_cases he : f = e
  · subst f
    rw [Function.update_self]
    exact mul_pos (by linarith [(step_bounds hb).2]) (hw _)
  rw [Function.update_of_ne he]; exact hw _

lemma det_change (h : Packed G b) (hb : 1 ≤ b) (hw : ∀ e, 0 < w e) (e : Fin m) :
    (S G (rescale b w e)).det = (S G w).det * (1 - stepSize b * leverage G w e) := by
  let u := edge G ℝ e
  let d := -(stepSize b * w e)
  have hm : S G (rescale b w e) = S G w + vecMulVec (d • u) u := by
    unfold S form
    rw [← add_sum_erase _ _ (mem_univ e), ← add_sum_erase univ
      (fun f ↦ w f • vecMulVec (edge G ℝ f) (edge G ℝ f)) (mem_univ e)]
    have he : ∀ f ∈ univ.erase e, rescale b w e f = w f :=
      fun f hf ↦ Function.update_of_ne (mem_erase.mp hf).1 _ _
    rw [Finset.sum_congr (s₁ := univ.erase e) rfl
      (fun f hf ↦ congrArg (fun t : ℝ ↦ t • vecMulVec (edge G ℝ f) (edge G ℝ f)) (he f hf)),
      smul_vecMulVec, add_right_comm, ← add_smul]
    simp only [rescale, Function.update_self, d]
    rw [sub_mul, one_mul, sub_eq_add_neg]
  have hd := (positive h hb hw).det_pos
  rw [hm, vecMulVec_eq Unit, det_add_replicateCol_mul_replicateRow
    (isUnit_iff_ne_zero.mpr hd.ne'), det_unique (n := Unit), Matrix.add_apply, Matrix.one_apply_eq,
    Matrix.mul_assoc]
  have he : (replicateRow Unit u * ((S G w)⁻¹ * replicateCol Unit (d • u))) default default =
      u ⬝ᵥ (S G w)⁻¹ *ᵥ (d • u) := by
    rfl
  rw [he, mulVec_smul, dotProduct_smul, smul_eq_mul]
  unfold d leverage u
  ring

private lemma log_step {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1/4) :
    -(c + c^2) ≤ Real.log (1-c) := by
  have ha : |c| < 1 := by rw [abs_of_pos hc]; linarith
  have h := (abs_le.mp (Real.abs_log_sub_add_sum_range_le ha 2)).1
  rw [abs_of_pos hc] at h
  norm_num [Finset.sum_range_succ] at h
  have h' : c ^ 3 / (1-c) ≤ c ^ 2 / 2 := by
    rw [div_le_iff₀ (by linarith : 0 < 1 - c)]
    nlinarith [mul_le_mul_of_nonneg_right hc' (sq_nonneg c)]
  linarith

private lemma log_penalty (hb : 1 ≤ b) (hw : ∀ e, 0 < w e) (e : Fin m) :
    (∑ f, Real.log (rescale b w e f)) =
      Real.log (1-stepSize b) + ∑ f, Real.log (w f) := by
  rw [← add_sum_erase _ _ (mem_univ e), ← add_sum_erase univ
    (fun f ↦ Real.log (w f)) (mem_univ e), ← add_assoc]
  congr 1
  · rw [rescale, Function.update_self, Real.log_mul (by linarith [(step_bounds hb).2]) (hw e).ne']
  · exact sum_congr rfl fun f hf ↦ by rw [rescale, Function.update_of_ne (mem_erase.mp hf).1]

/-- An offending edge gives a strict potential drop exceeding 1/(8b⁴). -/
lemma decrease (h : Packed G b) (hb : 1 ≤ b) (hw : ∀ e, 0 < w e)
    {e : Fin m} (he : threshold b < leverage G w e) :
    potential G b (rescale b w e) < potential G b w - 1 / (8 * (b:ℝ)^4) := by
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hbp : (0:ℝ) < b := by linarith
  obtain ⟨hc, hc'⟩ := step_bounds hb
  have hd := (positive h hb hw).det_pos
  have hd' := (positive h hb (rescale_positive hb hw e)).det_pos
  rw [det_change h hb hw] at hd'
  have hy := (mul_pos_iff_of_pos_left hd).mp hd'
  have hy' := Real.log_le_sub_one_of_pos hy
  have hl := div_le_div_of_nonneg_right (log_step hc hc') hbp.le
  have ha : -(stepSize b) * threshold b + (stepSize b + stepSize b ^ 2) / b ≤
      -(1 / (8 * (b:ℝ)^4)) := by
    unfold stepSize threshold
    field_simp
    linarith
  rw [potential, potential, det_change h hb hw, Real.log_mul hd.ne' hy.ne',
    log_penalty hb hw, add_div]
  rw [neg_div] at hl
  linarith only [hy', hl, ha, mul_lt_mul_of_pos_left he hc]

end ThinTrees.Frame
