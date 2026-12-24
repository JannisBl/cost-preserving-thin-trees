module

public import ThinTrees.MidpointData
public import ThinTrees.EntropyGaussian

@[expose] public section

/-! # Lifting a complete-assignment dual solution into the convex relaxation -/

noncomputable section
namespace ThinTrees.Midpoint

variable {V E G B : Type*}

theorem Semi.scale {M : Matrix V V ℝ} (hm : Semi M) {s : ℝ} (hs : 0 ≤ s) :
    Semi (s • M) where
  nn i j := mul_nonneg hs (hm.nn i j)
  symm i j := congrArg (s * ·) (hm.symm i j)
  diag i := by simp [hm.diag]
  tri i j k := by
    simpa only [Matrix.smul_apply, smul_eq_mul, mul_add] using
      mul_le_mul_of_nonneg_left (hm.tri i j k) hs

/-- The clipped variable h(v) at v = Mₑ / q. The slope of the potential
is `1 - clip A q x / A`, and its tangent intercept is `clip A q x ^ 2 / (2*A)`. -/
def clip (A q x : ℝ) := min (x / q) A

private theorem clip_bounds {A q x : ℝ} (ha : 0 < A) (hq : 0 < q) (hx : 0 ≤ x) :
    0 ≤ clip A q x ∧ clip A q x ≤ A ∧ q * clip A q x ≤ x :=
  ⟨le_min (div_nonneg hx hq.le) ha.le, min_le_right _ _,
    (le_div_iff₀' hq).mp (min_le_left _ _)⟩

private theorem clip_lower {A q x p : ℝ} (hq : 0 < q) (hp : p ≤ A * q) :
    min p x ≤ q * clip A q x := by
  rcases le_total (x / q) A with h | h
  · rw [clip, min_eq_left h, mul_div_cancel₀ _ hq.ne']
    exact min_le_right _ _
  · rw [clip, min_eq_right h, mul_comm]
    exact (min_le_left _ _).trans hp

private theorem intercept_bounds {A q x : ℝ} (ha : 0 < A) (hq : 0 < q) (hx : 0 ≤ x) :
    let u := clip A q x
    let c := u ^ 2 / (2*A)
    (0 ≤ c ∧ c ≤ A) ∧ q*c ≤ x/2 ∧ q*c + (1-u/A)*x ≤ x := by
  obtain ⟨hu,huA,hqu⟩ := clip_bounds ha hq hx
  dsimp only
  have hc : 0 ≤ clip A q x ^ 2 / (2*A) := by positivity
  have hu' := mul_le_mul_of_nonneg_left hqu hu
  refine ⟨⟨hc, ?_⟩, ?_, ?_⟩
  · apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [sq_nonneg A, pow_le_pow_left₀ hu huA 2]
  · field_simp
    nlinarith only [hu', mul_le_mul_of_nonneg_right huA hx]
  · field_simp
    nlinarith only [hu', mul_nonneg hu hx]

/-- Scaled tangent inequality. If x/q ≤ A there is equality. Otherwise
the extra slack is (clip(x/q) - u) times (x - q*clip(x/q)) divided by A. -/
theorem clip_tangent {A q x u : ℝ} (ha : 0 < A) (hq : 0 < q) (hu : u ≤ A) :
    let v := clip A q x
    q / (2 * A) * (u - v) ^ 2 ≤
      q * (u ^ 2 / (2 * A)) + (1 - u/A)*x -
        (q * (v ^ 2 / (2 * A)) + (1 - v/A)*x) := by
  have h : 0 ≤ (clip A q x - u) * (x - q * clip A q x) := by
    rcases le_total (x/q) A with h | h
    · rw [clip, min_eq_left h, mul_div_cancel₀ _ hq.ne', sub_self, mul_zero]
    · rw [clip, min_eq_right h]
      exact mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr ((le_div_iff₀' hq).mp h))
  dsimp only
  field_simp
  linarith only [h]

namespace Program

variable (P : Program V E G B) (M : Matrix V V ℝ) (σ : E → ℝ)

def reward (e : E) := if σ e = 1 then min (P.p e) (P.read M e) else 0
def h (a : G) := clip P.A (P.q a) (P.read M (P.edge a))

/-- The witness constructed from a dual distance matrix. -/
def lift : Point V E G B where
  N := M
  s := P.reward M σ
  u := P.h M
  c a := P.h M a ^ 2 / (2 * P.A)
  D a := (1 - P.h M a / P.A) • M
  r a e := σ e * P.h M a
  K b := Matrix.of fun i j => Real.exp (-(P.t b * M i j))
  z b e := σ e * (1 - Real.exp (-(P.t b * P.read M e)))

private theorem h_bounds (hm : Semi M) (a : G) :
    0 ≤ P.h M a ∧ P.h M a ≤ P.A ∧ P.q a * P.h M a ≤ P.read M (P.edge a) :=
  clip_bounds P.A_pos (P.grid_pos a) (hm.nn _ _)

private theorem lift_tangent (hm : Semi M) (hs : ∀ e, σ e = 1 ∨ σ e = -1)
    (a b : G) (e : E) :
    P.q b / (2*P.A) * ((P.lift M σ).r a e - (P.lift M σ).r b e) ^ 2 ≤
      P.q b * (P.lift M σ).c a + P.read ((P.lift M σ).D a) (P.edge b) -
      P.psi (P.lift M σ) b := by
  have he : (σ e * P.h M a - σ e * P.h M b) ^ 2 = (P.h M a - P.h M b) ^ 2 := by
    rcases hs e with he | he <;> rw [he] <;> ring
  simp only [psi, lift, he, read, Matrix.smul_apply, smul_eq_mul]
  exact clip_tangent P.A_pos (P.grid_pos b) (P.h_bounds M hm a).2.1

private theorem lift_own (hm : Semi M) (hs : ∀ e, σ e = 1 ∨ σ e = -1) (a : G) :
    2 * P.reward M σ (P.edge a) - P.read M (P.edge a) ≤
      P.q a * (σ (P.edge a) * P.h M a) := by
  have hlo : min (P.p (P.edge a)) (P.read M (P.edge a)) ≤ P.q a * P.h M a :=
    clip_lower (P.grid_pos a) (P.grid_min a)
  rcases hs (P.edge a) with h | h
  · simp only [reward, h, ite_true, one_mul]
    linarith only [hlo, min_le_right (P.p (P.edge a)) (P.read M (P.edge a))]
  · norm_num [reward, h]
    linarith only [(P.h_bounds M hm a).2.2]

private theorem lift_score (hm : Semi M) (hs : ∀ e, σ e = 1 ∨ σ e = -1)
    (b : B) (e : E) (h : P.t b * P.p e ≤ P.ε) :
    P.t b * ((2 - P.ε / 2) * P.reward M σ e - P.read M e) ≤
      σ e * (1 - Real.exp (-(P.t b * P.read M e))) := by
  rcases hs e with he | he
  · simp only [reward, he, ite_true, one_mul]
    exact exp_kernel_score (hm.nn _ _) (P.prize_nn e) (P.bin_nn b) h
  · norm_num [reward, he]
    linarith only [exp_kernel_upper (P.t b * P.read M e)]

variable [DecidableEq E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]

theorem lift_feasible (hm : Semi M) (hd : ∀ i j, M i j ≤ 2)
    (hs : ∀ e, σ e = 1 ∨ σ e = -1)
    (v : V → H) (hv : ∀ i j, M i j = ‖v i - v j‖ ^ 2) [Fintype V] :
    P.Feasible σ ∅ (P.lift M σ) := by
  have hc (a : G) := intercept_bounds P.A_pos (P.grid_pos a)
    (show 0 ≤ P.read M (P.edge a) from hm.nn _ _)
  have hk (b : B) : ((P.lift M σ).K b).PosSemidef := by
    simpa only [lift, neg_mul] using gaussian_kernel_posSemidef v hv (P.bin_nn b)
  exact {
    semi := hm
    diameter := hd
    score_box := fun e => by
      have hmin := le_min (P.prize_nn e) (show 0 ≤ P.read M e from hm.nn _ _)
      simp only [lift, reward]
      split <;> simp [hmin]
    sub := fun a => hm.scale (sub_nonneg.mpr
      ((div_le_one P.A_pos).mpr (P.h_bounds M hm a).2.1))
    residual := fun a => by
      convert hm.scale (div_nonneg (P.h_bounds M hm a).1 P.A_pos.le) using 1
      simp only [lift]
      module
    u_box := fun a => ⟨(P.h_bounds M hm a).1, (P.h_bounds M hm a).2.1⟩
    c_box := fun a => (hc a).1
    qc := fun a => (hc a).2.1
    psi_le := fun a => (hc a).2.2
    r_fixed := fun _ _ _ => rfl
    own := P.lift_own M σ hm hs
    bessel := fun a => by
      simp only [lift, Finset.sum_empty, zero_div, add_zero]
      exact le_of_eq (mul_div_cancel₀ _ (mul_ne_zero two_ne_zero P.A_pos.ne')).symm
    tangent := fun a b _ => P.lift_tangent M σ hm hs a b
    psd := hk
    diag := fun b i => by simp [lift, hm.diag]
    kernel := fun b i j _ => exp_kernel_upper (P.t b * M i j)
    z_fixed := fun _ _ _ => rfl
    score := P.lift_score M σ hm hs
    entropy := fun b F => by
      rw [Finset.inter_empty, Finset.sum_empty]
      exact mul_nonneg (by norm_num) (logdet_one_add_nonneg ((hk b).submatrix _))
  }

/-- Lemma 3.2, first assertion, stated for every bounded dual witness.
The semidefinite duality argument before Lemma 3.2 supplies such a witness
whose objective equals the optimum deletion cost. -/
theorem dual_le_value [Fintype V] [Fintype E] (hm : Semi M) (hd : ∀ i j, M i j ≤ 2)
    (hs : ∀ e, σ e = 1 ∨ σ e = -1) (v : V → H)
    (hv : ∀ i j, M i j = ‖v i - v j‖ ^ 2) :
    P.objective M (P.reward M σ) ≤ P.value σ ∅ :=
  P.objective_le_value (P.lift_feasible M σ hm hd hs v hv)

end Program
end ThinTrees.Midpoint
