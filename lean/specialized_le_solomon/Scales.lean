module

public import ThinTrees.LightSpanner

@[expose] public section

/-! # Summing the spanner charges over all length scales

Starting with the bin of lower endpoint `2 * W`, halve the lower endpoint
until every edge has appeared. The ratio between the scales in a potential
difference is a power of two. This makes the sum telescope with a shift of
`q` bins. Only the last `q` terms and the geometric sum of bin widths remain.
-/

noncomputable section
namespace ThinTrees.LS

open Finset

private def scale (W : ℝ) (i : ℕ) : ℝ := 2 * W * (1 / 2 : ℝ)^i

private theorem scale_bounds {W : ℝ} (hW : 0 < W) (i : ℕ) :
    0 < scale W i ∧ scale W i ≤ 2 * W := by
  unfold scale
  exact ⟨by positivity, mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num))⟩

private theorem scale_shift (W : ℝ) (q i : ℕ) :
    scale W i / 2^q = scale W (q + i) := by
  unfold scale
  rw [pow_add, one_div_pow, one_div_pow]
  ring

private theorem scale_sum {W : ℝ} (hW : 0 < W) (n : ℕ) :
    ∑ i ∈ range n, scale W i ≤ 4 * W := by
  have h : (∑ i ∈ range n, (1 / 2 : ℝ)^i) ≤ 2 := by
    linarith only [geom_sum_mul (1 / 2 : ℝ) n, pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) n]
  unfold scale
  rw [← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 2 * W)]

/-- The first bin lower endpoint at or below `w` gives the correct half-open
interval even if the weight lies exactly on a dyadic boundary. -/
private theorem scale_bin {W w : ℝ} (hW : 0 < W) (hw : 0 < w) (hw' : w ≤ 2 * W) :
    ∃ i : ℕ, scale W i ≤ w ∧ w < 2 * scale W i := by
  have he : ∃ i : ℕ, scale W i ≤ w := by
    obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one (div_pos hw (by positivity : 0 < 2 * W))
      (by norm_num : (1:ℝ)/2 < 1)
    exact ⟨i, ((lt_div_iff₀' (by positivity : 0 < 2 * W)).mp hi).le⟩
  refine ⟨Nat.find he, Nat.find_spec he, ?_⟩
  cases hi : Nat.find he with
  | zero => simp only [scale, pow_zero, mul_one]; linarith
  | succ i =>
    have hp := lt_of_not_ge (Nat.find_min he (show i < Nat.find he by omega))
    unfold scale at hp ⊢
    rw [pow_succ]
    linarith

/-- A finite prefix of the bins covers every edge. The bound below will
be independent of the length of this prefix. -/
private theorem cover_scales {E : Type} (F : Finset E) (w : E → ℝ)
    {W : ℝ} (hW : 0 < W) (hw : ∀ e ∈ F, 0 < w e ∧ w e ≤ 2 * W) :
    ∃ n : ℕ, (∑ e ∈ F, w e) ≤ ∑ i ∈ range n,
      ∑ e ∈ F.filter (fun e => scale W i ≤ w e ∧ w e < 2 * scale W i), w e := by
  choose! j hj using fun e he => scale_bin hW (hw e he).1 (hw e he).2
  refine ⟨F.sup j + 1, ?_⟩
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro e he
  have hm : j e ∈ range (F.sup j + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup he))
  have hle := Finset.single_le_sum
    (f := fun i => if scale W i ≤ w e ∧ w e < 2 * scale W i then w e else 0)
    (fun i _ => ite_nonneg (hw e he).1.le le_rfl) hm
  rwa [ite_eq_left (hj e he)] at hle

private theorem sum_shift_le (f : ℕ → ℝ) {C : ℝ}
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ C) (q n : ℕ) :
    ∑ i ∈ range n, (f (q + i) - f i) ≤ q * C := by
  have hfirst : 0 ≤ ∑ i ∈ range q, f i := sum_nonneg fun i _ => (hf i).1
  have hlast : (∑ i ∈ range q, f (n + i)) ≤ q * C := by
    simpa only [card_range, nsmul_eq_mul] using
      (sum_le_card_nsmul (range q) (fun i => f (n + i)) C (fun i _ => (hf _).2))
  rw [sum_sub_distrib, ← sum_range_add_sub_sum_range f q n, Nat.add_comm q n,
    sum_range_add f n q]
  linarith

/-- Choose a dyadic scale ratio between `K/δ` and twice that value.
Its exponent grows only logarithmically in the inverse accuracy. -/
private theorem ratio_shift {K δ : ℝ} (hK : 1 ≤ K) (hδ : 0 < δ) (hδ' : δ < 1/2) :
    ∃ q : ℕ, K / δ ≤ (2:ℝ)^q ∧ (2:ℝ)^q ≤ 2 * K / δ ∧
      (q:ℝ) ≤ 2 * (K + 1) * Real.log (2 / δ) ∧ 1 ≤ Real.log (2 / δ) := by
  have hlog : 1 ≤ Real.log (2 / δ) := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 2 ^ 2)
      (show (2:ℝ)^2 ≤ 2 / δ by rw [le_div_iff₀ hδ]; linarith)
    rw [Real.log_pow] at h
    norm_num at h
    linarith [Real.log_two_gt_d9]
  obtain ⟨i, hi, hi'⟩ := exists_nat_pow_near
    (show 1 ≤ K / δ by rw [le_div_iff₀ hδ]; linarith) (by norm_num : (1:ℝ) < 2)
  have hup : (2:ℝ)^(i+1) ≤ 2 * K / δ := by
    rw [pow_succ, mul_div_assoc]
    linarith
  refine ⟨i+1, hi'.le, hup, ?_, hlog⟩
  have hl := Real.log_le_log (by positivity) hup
  rw [Real.log_pow, mul_comm 2 K, mul_div_assoc, Real.log_mul (by positivity) (by positivity)] at hl
  have hhalf : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  linarith only [hl, mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg (α := ℝ) (i+1)),
    Real.log_le_sub_one_of_pos (by positivity : 0 < K),
    mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ K)]

/-- A uniform bound on the total weight from a potential estimate on
each bin. The ratio constant `K` and the charge constant `A` are independent
of the weights, their number, and the number of scales. -/
theorem sum_scales {A K : ℝ} (hA : 1 ≤ A) (hK : 1 ≤ K) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ δ : ℝ, 0 < δ → δ < 1/2 →
      ∃ q : ℕ, K/δ ≤ (2:ℝ)^q ∧ (2:ℝ)^q ≤ 2*K/δ ∧
        ∀ {E : Type} (F : Finset E) (w : E → ℝ) (W χ : ℝ) (φ : ℝ → ℝ),
          0 < W → 1 ≤ χ → (∀ e ∈ F, 0 < w e ∧ w e ≤ 2*W) →
          (∀ s : ℝ, 0 < s → s ≤ 2*W → 0 ≤ φ s ∧ φ s ≤ A*W) →
          (∀ L : ℝ, 0 < L → L ≤ 2*W →
            (∑ e ∈ F.filter (fun e => L ≤ w e ∧ w e < 2*L), w e) ≤
              A * (χ/δ + 1/δ^2) * (φ (L / 2^q) - φ L + L)) →
          (∑ e ∈ F, w e) ≤ D * (χ/δ + 1/δ^2) * Real.log (2/δ) * W := by
  refine ⟨A * (2 * (K + 1) * A + 4), one_le_mul_of_one_le_of_one_le hA ?_, ?_⟩
  · linarith [show 0 ≤ 2 * (K + 1) * A by positivity]
  intro δ hδ hδ'
  obtain ⟨q, hq, hq', hqlog, hlog⟩ := ratio_shift hK hδ hδ'
  refine ⟨q, hq, hq', ?_⟩
  intro E F w W χ φ hW hχ hw hφ hbin
  obtain ⟨n, hn⟩ := cover_scales F w hW hw
  have ht := sum_shift_le (fun i => φ (scale W i))
    (fun i => hφ _ (scale_bounds hW i).1 (scale_bounds hW i).2) q n
  refine hn.trans ?_
  apply le_trans (Finset.sum_le_sum (s := range n)
    (fun i _ => hbin _ (scale_bounds hW i).1 (scale_bounds hW i).2))
  simp only [scale_shift, ← Finset.mul_sum, Finset.sum_add_distrib]
  calc
    _ ≤ A * (χ/δ + 1/δ^2) * ((q:ℝ) * (A * W) + 4 * W) :=
      mul_le_mul_of_nonneg_left (add_le_add ht (scale_sum hW n)) (by positivity)
    _ ≤ A * (χ/δ + 1/δ^2) *
          (2 * (K+1) * Real.log (2/δ) * (A*W) + 4 * Real.log (2/δ) * W) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add (mul_le_mul_of_nonneg_right hqlog (by positivity))
        (mul_le_mul_of_nonneg_right (by linarith) hW.le)
    _ = _ := by ring

end ThinTrees.LS
