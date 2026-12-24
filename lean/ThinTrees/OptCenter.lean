module

public import ThinTrees.OptKernel

@[expose] public section

/-! # The explicit feasible ball for Lemma 3.6

The proof carries out the scalar movement bounds directly in each test.
This gives uniform rational radii for the linear and quadratic tests,
with the two smaller bounds depending on the individual prizes and scales.
-/

noncomputable section
namespace ThinTrees.Midpoint.Program

private theorem semi_bounds {V : Type*} {M : Matrix V V ℝ}
    (hs : ∀ i j, M i j = M j i) (hd : ∀ i, M i i = 0)
    (l u : ℝ) (hl : 0 ≤ l) (hu : u ≤ 2*l)
    (hb : ∀ i j, i ≠ j → l ≤ M i j ∧ M i j ≤ u) : Semi M := by
  have hn (i j) : 0 ≤ M i j := by
    by_cases h : i = j
    · rw [h, hd]
    exact hl.trans (hb i j h).1
  refine ⟨hn, hs, hd, fun i j k => ?_⟩
  by_cases hij : i = j
  · simp [hij, hd]
  by_cases hjk : j = k
  · simp [hjk, hd]
  by_cases hik : i = k
  · rw [hik, hd]; exact add_nonneg (hn _ _) (hn _ _)
  linarith only [(hb i k hik).2, (hb i j hij).1, (hb j k hjk).1, hu]

variable {E G B : Type*} [DecidableEq E] [Fintype E] [Fintype B]
  {P : Program (E × Bool) E G B} {σ : E → ℝ} {U : Finset E}
  {X : Point (E × Bool) E G B}

structure Interior (P : Program (E × Bool) E G B) (σ : E → ℝ) (U : Finset E)
    (X : Point (E × Bool) E G B) : Prop where
  data : P.Data σ
  slice : P.Slice σ U X
  close : Close (P.center σ U) X P.radius

namespace Interior

variable (h : P.Interior σ U X)
include h

theorem N {i j : E × Bool} (hij : i ≠ j) : 99/100 ≤ X.N i j ∧ X.N i j ≤ 101/100 := by
  have hc := abs_le.mp ((h.close.N i j).trans radius_small.1)
  simp only [center, Matrix.of_apply, ite_eq_right hij] at hc
  constructor <;> linarith only [hc]

theorem readN (e : E) : 99/100 ≤ P.read X.N e ∧ P.read X.N e ≤ 101/100 :=
  h.N (by simp [h.data.left, h.data.right])

theorem D (a : G) {i j : E × Bool} (hij : i ≠ j) :
    374/1000 ≤ X.D a i j ∧ X.D a i j ≤ 501/1000 := by
  have hc := abs_le.mp ((h.close.D a i j).trans radius_small.1)
  simp only [center, Matrix.of_apply, ite_eq_right hij] at hc
  split at hc <;> constructor <;> linarith only [hc]

theorem s (e : E) : 0 ≤ X.s e ∧ X.s e ≤ P.p e ∧ X.s e ≤ 1/6 := by
  have hc := abs_le.mp ((h.close.s e).trans (radius_prize e))
  simp only [center] at hc
  exact ⟨by linarith [(h.data.prizes e).1], by linarith [(h.data.prizes e).1],
    by linarith [(h.data.prizes e).2]⟩

theorem c (a : G) : 1/40 ≤ X.c a ∧ X.c a ≤ 1/16 := by
  have hc := abs_le.mp ((h.close.c a).trans radius_small.1)
  simp only [center] at hc
  constructor <;> linarith

theorem u (a : G) : 0 ≤ X.u a ∧ X.u a ≤ 1/16 := by
  have hc := abs_le.mp ((h.close.u a).trans radius_small.1)
  simp only [center] at hc
  constructor <;> linarith

theorem qc (a : G) : P.q a * X.c a ≤ 1/4 := by
  nlinarith only [(h.c a).2, h.data.max_q a, P.grid_pos a]

theorem own (a : G) :
    2 * X.s (P.edge a) - P.read X.N (P.edge a) ≤ P.q a * X.r a (P.edge a) := by
  have hr : -1/16 ≤ X.r a (P.edge a) := by
    have hc := abs_le.mp ((h.close.r a (P.edge a)).trans radius_small.1)
    simp only [center] at hc
    split at hc
    · linarith
    rcases h.data.sign (P.edge a) with he | he <;> rw [he] at hc <;> linarith
  nlinarith only [(h.s (P.edge a)).2.2, (h.readN (P.edge a)).1,
    mul_le_mul_of_nonneg_left hr (P.grid_pos a).le, h.data.max_q a]

theorem bessel (a : G) :
    X.u a ^ 2 + (∑ e ∈ U, X.r a e ^ 2) / 2 ≤ 2 * P.A * X.c a := by
  have hq : ∑ e ∈ U, X.r a e ^ 2 ≤ 1/1000 := by
    apply h.data.free_sq
    intro e he
    simpa [center, he] using h.close.r a e
  have hA := h.data.four_le
  nlinarith only [hq, (h.c a).1, hA,
    pow_le_pow_left₀ (h.u a).1 (h.u a).2 2,
    mul_le_mul_of_nonneg_left (h.c a).1 P.A_pos.le]

theorem tangent (a b : G) (hab : P.edge a ≠ P.edge b) (e : E) :
    P.q b / (2 * P.A) * (X.r a e - X.r b e) ^ 2 ≤
      P.q b * X.c a + P.read (X.D a) (P.edge b) - P.psi X b := by
  have hq : P.q b / (2 * P.A) ≤ 1 := by
    rw [div_le_iff₀ (by have := P.A_pos; positivity)]
    linarith [h.data.max_q b, h.data.four_le]
  have hr : (X.r a e - X.r b e)^2 ≤ (1/500 : ℝ)^2 := by
    have ha := abs_le.mp ((h.close.r a e).trans radius_small.1)
    have hb := abs_le.mp ((h.close.r b e).trans radius_small.1)
    simp only [center] at ha hb
    exact sq_le_sq.mpr (by rw [abs_of_pos (by norm_num : (0:ℝ)<1/500)]
                           exact abs_le.mpr ⟨by linarith, by linarith⟩)
  have hc : -1/500 ≤ X.c a - X.c b := by
    have ha := abs_le.mp ((h.close.c a).trans radius_small.1)
    have hb := abs_le.mp ((h.close.c b).trans radius_small.1)
    simp only [center] at ha hb
    linarith
  have ha := abs_le.mp ((h.close.D a (P.left (P.edge b)) (P.right (P.edge b))).trans radius_small.1)
  have hb := abs_le.mp ((h.close.D b (P.left (P.edge b)) (P.right (P.edge b))).trans radius_small.1)
  simp [center, h.data.left, h.data.right, Ne.symm hab] at ha hb
  simp only [psi, read, h.data.left, h.data.right]
  linarith only [mul_le_mul hq hr (sq_nonneg _) zero_le_one, ha, hb,
    mul_le_mul_of_nonneg_left hc (P.grid_pos b).le, h.data.max_q b]

theorem scale (b : B) : P.radius ≤ P.lam b := by
  have hr := radius_bin (P' := P) b
  rw [le_div_iff₀ (by positivity)] at hr
  nlinarith only [hr, h.data.radius_pos,
    mul_nonneg h.data.radius_pos.le (Nat.cast_nonneg (α := ℝ) (Fintype.card (E × Bool)))]

theorem kernel (b : B) (i j : E × Bool) (hij : i ≠ j) :
    1 - X.K b i j ≤ P.t b * X.N i j := by
  have hk := abs_le.mp ((h.close.K b i j).trans (h.scale b))
  rw [center_K b hij] at hk
  linarith only [hk, (lam_le (P' := P) b).2, h.data.bin_pos b,
    mul_le_mul_of_nonneg_left (h.N hij).1 (P.bin_nn b)]

theorem score (b : B) (e : E) :
    P.t b * ((2 - P.ε / 2) * X.s e - P.read X.N e) ≤ X.z b e := by
  have hz : -2 * P.lam b ≤ X.z b e := by
    have hc := abs_le.mp ((h.close.z b e).trans (h.scale b))
    simp only [center] at hc
    split at hc
    · linarith [h.data.lam_pos b]
    rcases h.data.sign e with he | he <;> rw [he] at hc <;> linarith [h.data.lam_pos b]
  have hu : (2 - P.ε/2) * X.s e - P.read X.N e ≤ -1/4 := by
    nlinarith only [(h.s e).2.2, (h.readN e).1, mul_nonneg P.eps_pos.le (h.s e).1]
  linarith only [mul_le_mul_of_nonneg_left hu (P.bin_nn b), hz, (lam_le (P' := P) b).2]

theorem feasible : P.Feasible σ U X where
  semi := semi_bounds h.slice.N_symm h.slice.N_diag (99/100) (101/100)
    (by norm_num) (by norm_num) (fun _ _ hij => h.N hij)
  diameter i j := by
    by_cases hij : i = j
    · rw [hij, h.slice.N_diag]; norm_num
    linarith [(h.N hij).2]
  score_box e := ⟨(h.s e).1, le_min (h.s e).2.1 (by linarith [(h.readN e).1, (h.s e).2.2])⟩
  sub a := semi_bounds (h.slice.D_symm a) (h.slice.D_diag a) (374/1000) (501/1000)
    (by norm_num) (by norm_num) (fun _ _ hij => h.D a hij)
  residual a := by
    apply semi_bounds _ _ (48/100) (65/100) (by norm_num) (by norm_num)
    · intro i j hij
      rw [Matrix.sub_apply]
      constructor <;> linarith only [h.N hij, h.D a hij]
    · intro i j
      rw [Matrix.sub_apply, Matrix.sub_apply, h.slice.N_symm i j, h.slice.D_symm a i j]
    · intro i
      simp [h.slice.N_diag, h.slice.D_diag]
  u_box a := ⟨(h.u a).1, by linarith [(h.u a).2, h.data.four_le]⟩
  c_box a := ⟨by linarith [(h.c a).1], by linarith [(h.c a).2, h.data.four_le]⟩
  qc a := by linarith [h.qc a, (h.readN (P.edge a)).1]
  psi_le a := by
    unfold psi read
    have he : P.left (P.edge a) ≠ P.right (P.edge a) := by simp [h.data.left, h.data.right]
    linarith only [h.qc a, (h.N he).1, (h.D a he).2]
  r_fixed := h.slice.r_fixed
  own := h.own
  bessel := h.bessel
  tangent := h.tangent
  psd b := (h.data.ball_pd h.slice h.close b).posSemidef
  diag := h.slice.K_diag
  kernel := h.kernel
  z_fixed := h.slice.z_fixed
  score b e _ := h.score b e
  entropy b F := by
    rcases F.eq_empty_or_nonempty with rfl | hf
    · simp only [Finset.empty_inter, Finset.sum_empty]
      exact mul_nonneg (by norm_num) (logdet_one_add_nonneg
        ((h.data.ball_pd h.slice h.close b).posSemidef.submatrix _))
    linarith only [h.data.ball_entropy h.slice h.close b hf]

end Interior

theorem Data.center_interior (h : P.Data σ) (U : Finset E) : P.Interior σ U (P.center σ U) := by
  refine ⟨h, h.center_slice U, ?_⟩
  constructor <;> intros <;> simpa using h.radius_pos.le

end ThinTrees.Midpoint.Program
