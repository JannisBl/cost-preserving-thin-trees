module

public import ThinTrees.ClustersKernels
public import ThinTrees.ClustersProjection
public import ThinTrees.ClustersScale

@[expose] public section

/-!
# Lemma 3.5, local density of indispensable edges (`lem:clusters`)

A cluster cover is specified by one representative for each cluster and a
short walk from each covered endpoint to a representative. Thus the proof
also works for overlapping clusters of the stated diameter.
-/

noncomputable section
namespace ThinTrees.Chords.Data

variable {V E : Type*} [Fintype E] [DecidableEq E] {x : Data V E} {p : E → ℝ}
  {F : Finset E} {l : ℝ}

namespace Relaxed

omit [DecidableEq E] in
lemma scale_pos (h : x.Relaxed) (hl : 0 < l) : 0 < x.scale l :=
  div_pos h.ε_pos (mul_pos (mul_pos (by norm_num) h.A_pos) hl)

/-- Each useful chord in this bin scores at least θ = εtℓ. -/
lemma bin_score (h : x.Relaxed) (hk : x.Kernels p) (hl : 0 < l)
    {e : E} (he : e ∈ x.J) (hbin : l ≤ x.w e ∧ x.w e < 2*l)
    {z : ℝ} (hscore : x.scale l * p e ≤ x.ε →
      x.scale l * ((2 - x.ε / 2) * x.s e - x.n e) ≤ z) :
    x.ε ^ 4 / 16 ≤ z := by
  obtain ⟨hw, hw'⟩ := h.weight_bounds he
  have hn : l ≤ x.n e := hbin.1.trans hw'
  have hn' : x.n e < 4 * l := by linarith only [hw, hbin.2]
  have ht := h.scale_pos hl
  have hε := h.ε_pos
  have hp : x.scale l * p e ≤ x.ε := by
    calc
      _ ≤ x.scale l * (x.A * (4 * l)) := by
        gcongr
        exact (hk.usefulPrize e he).trans (mul_le_mul_of_nonneg_left hn'.le h.A_pos.le)
      _ = x.ε := by
        have := h.A_pos
        unfold scale
        field_simp
  have hgain : 3 / 2 * x.ε * x.n e ≤ (2 - x.ε / 2) * x.s e - x.n e := by
    linarith only [h.useful e he, mul_le_mul_of_nonneg_left (h.score_le e he) hε.le]
  calc
    _ = x.scale l * (x.ε * l) := by unfold scale A; field_simp; norm_num
    _ ≤ x.scale l * ((2 - x.ε / 2) * x.s e - x.n e) := by
      apply mul_le_mul_of_nonneg_left _ ht.le
      refine le_trans ?_ hgain
      linarith only [mul_le_mul_of_nonneg_left hn hε.le, mul_nonneg hε.le hl.le]
    _ ≤ _ := hscore hp

omit [DecidableEq E] in
lemma residual_error (h : x.Relaxed) (hl : 0 < l) :
    128 * x.scale l * x.β * l ≤ (x.ε ^ 4 / 16) ^ 2 / 2 := by
  have := h.ε_pos
  unfold scale β A
  field_simp
  norm_num

end Relaxed

namespace Feasible

variable [Fintype V]

/-- Aggregate the kernel constraint over the covered endpoint slots. -/
lemma covered_kernel (h : x.Feasible) (hl : 0 < l) {K : Matrix V V ℝ}
    (hK : K.PosSemidef) (hd : ∀ i, K i i = 1)
    (hker : ∀ i j, i ≠ j → 1 - K i j ≤ x.scale l * x.N i j)
    {r : ℕ} (hr : 1 ≤ r) (rep : Fin r → V) {adj : V → V → Prop}
    (hcover : ∀ e ∈ F, ∀ a ∈ [x.left e, x.right e], ∃ i len,
      x.Walk adj (fun _ ↦ True) a (rep i) len ∧ len ≤ x.β * l) :
    Real.log (1 + K.submatrix (x.endpoints F) (x.endpoints F)).det ≤
      r * Real.log (1 + 2 * (F.card : ℝ) / r) + 8 * F.card * x.scale l * x.β * l := by
  have ht := h.scale_pos hl
  have hc (j : F × Bool) : ∃ c, 1 - K (x.endpoints F j) (rep c) ≤ x.scale l * (2 * (x.β * l)) := by
    have hm : x.endpoints F j ∈ [x.left j.1, x.right j.1] := by
      rcases j with ⟨a, b⟩
      cases b <;> simp [endpoints]
    obtain ⟨c, d, hp, hd'⟩ := hcover j.1 j.1.property _ hm
    refine ⟨c, ?_⟩
    by_cases he : x.endpoints F j = rep c
    · have hβ : 0 < x.β := div_pos (pow_pos h.ε_pos 3) (mul_pos (by norm_num) h.A_pos)
      rw [he, hd, sub_self]
      positivity
    exact (hker _ _ he).trans (mul_le_mul_of_nonneg_left
      ((h.le_twice_length hp).trans (by gcongr)) ht.le)
  have hdet := Clusters.covered_logdet hK hd (x.endpoints F) hr rep hc
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, Nat.cast_mul,
    Nat.cast_ofNat, mul_comm (F.card : ℝ) 2] at hdet
  exact hdet.trans (by apply le_of_eq; ring)

/-- Lemma 3.5. Take F to consist of all chords in the bin with endpoints
covered by the given clusters. The implicit constant is made explicit. -/
theorem clusters (h : x.Feasible) (hK : x.Kernels p) (hF : F ⊆ x.J)
    (hl : 0 < l) (hdy : ∃ k : ℤ, l = (2 : ℝ)^k)
    (hbin : ∀ e ∈ F, l ≤ x.w e ∧ x.w e < 2*l)
    {r : ℕ} (hr : 1 ≤ r) (rep : Fin r → V) {adj : V → V → Prop}
    (hcover : ∀ e ∈ F, ∀ a ∈ [x.left e, x.right e], ∃ i len,
      x.Walk adj (fun _ ↦ True) a (rep i) len ∧ len ≤ x.β * l) :
    (F.card : ℝ) ≤ 245760 * (x.ε ^ 8)⁻¹ * Real.log (2 / x.ε) * r := by
  have hε := h.ε_pos
  have hε' : x.ε ≤ 1 := by linarith [h.ε_le]
  apply Clusters.count_bound hε hε' (Nat.cast_nonneg _)
    (by exact_mod_cast (show 0 < r from hr))
  rcases F.eq_empty_or_nonempty with h0 | ⟨e, he⟩
  · simp [h0]
  have hpr : p e / (2*x.A) ≤ x.w e := by
    refine (div_le_iff₀ (by have := h.A_pos; positivity)).mpr ?_
    linarith only [hK.usefulPrize e (hF he),
      mul_le_mul_of_nonneg_left (h.weight_bounds (hF he)).1 h.A_pos.le]
  have hmax : x.w e ≤ 2 := (h.weight_bounds (hF he)).2.trans (hK.diameter _ _)
  obtain ⟨K, z, hps, hd, hker, hscore, hent⟩ := hK.bin l hl hdy
    ⟨e, x.w e, (hbin e he).1, (hbin e he).2, hpr, hmax⟩
  have hdet := h.covered_kernel hl hps hd hker hr rep hcover
  have herr := mul_le_mul_of_nonneg_left (h.residual_error hl) (Nat.cast_nonneg (α := ℝ) F.card)
  calc
    _ = ∑ _i ∈ F, (x.ε ^ 4 / 16) ^ 2 := by simp
    _ ≤ ∑ i ∈ F, z i ^ 2 := Finset.sum_le_sum fun i hi ↦
      pow_le_pow_left₀ (by positivity) (h.bin_score hK hl (hF hi) (hbin i hi) (hscore i)) 2
    _ ≤ _ := by linarith only [hent F, hdet, herr]

end Feasible
end ThinTrees.Chords.Data
