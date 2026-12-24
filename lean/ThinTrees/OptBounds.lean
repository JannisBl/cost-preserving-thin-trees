module

public import ThinTrees.OptData

@[expose] public section

/-! # Outer bounds for Lemma 3.6 -/

noncomputable section
namespace ThinTrees.Midpoint.Program

open Matrix

variable {V E G B : Type*}
variable (P : Program V E G B) [DecidableEq E]

/-- The tests checked exactly before any log determinants are queried. -/
structure Explicit (σ : E → ℝ) (U : Finset E) (X : Point V E G B) : Prop where
  semi : Semi X.N
  diameter (i j : V) : X.N i j ≤ 2
  score_box (e : E) : 0 ≤ X.s e ∧ X.s e ≤ min (P.p e) (P.read X.N e)
  sub (a : G) : Semi (X.D a)
  residual (a : G) : Semi (X.N - X.D a)
  u_box (a : G) : 0 ≤ X.u a ∧ X.u a ≤ P.A
  c_box (a : G) : 0 ≤ X.c a ∧ X.c a ≤ P.A
  qc (a : G) : P.q a * X.c a ≤ P.read X.N (P.edge a) / 2
  psi_le (a : G) : P.psi X a ≤ P.read X.N (P.edge a)
  r_fixed (a : G) (e : E) : e ∉ U → X.r a e = σ e * X.u a
  own (a : G) : 2 * X.s (P.edge a) - P.read X.N (P.edge a) ≤ P.q a * X.r a (P.edge a)
  bessel (a : G) : X.u a ^ 2 + (∑ e ∈ U, X.r a e ^ 2) / 2 ≤ 2 * P.A * X.c a
  tangent (a b : G) : P.edge a ≠ P.edge b → ∀ e,
    P.q b / (2 * P.A) * (X.r a e - X.r b e) ^ 2 ≤
      P.q b * X.c a + P.read (X.D a) (P.edge b) - P.psi X b
  psd (b : B) : (X.K b).PosSemidef
  diag (b : B) (i : V) : X.K b i i = 1
  kernel (b : B) (i j : V) : i ≠ j → 1 - X.K b i j ≤ P.t b * X.N i j
  z_fixed (b : B) (e : E) : e ∉ U → X.z b e = σ e * (1 - P.read (X.K b) e)
  score (b : B) (e : E) : P.t b * P.p e ≤ P.ε →
    P.t b * ((2 - P.ε / 2) * X.s e - P.read X.N e) ≤ X.z b e

def margin (U : Finset E) (X : Point V E G B) (b : B) (F : Finset E) : ℝ :=
  16 * Real.log (1 + (X.K b).submatrix (P.endpoints F) (P.endpoints F)).det -
    ∑ e ∈ F ∩ U, X.z b e ^ 2

variable {P} {σ : E → ℝ} {U : Finset E} {X : Point V E G B}

theorem Feasible.explicit (h : P.Feasible σ U X) : P.Explicit σ U X :=
  ⟨h.semi, h.diameter, h.score_box, h.sub, h.residual, h.u_box, h.c_box, h.qc, h.psi_le,
    h.r_fixed, h.own, h.bessel, h.tangent, h.psd, h.diag, h.kernel, h.z_fixed, h.score⟩

theorem Feasible.margin (h : P.Feasible σ U X) (b : B) (F : Finset E) :
    0 ≤ P.margin U X b F := sub_nonneg.mpr (h.entropy b F)

theorem Explicit.feasible (h : P.Explicit σ U X)
    (hm : ∀ b F, F.Nonempty → 0 ≤ P.margin U X b F) : P.Feasible σ U X := by
  refine ⟨h.semi, h.diameter, h.score_box, h.sub, h.residual, h.u_box, h.c_box, h.qc, h.psi_le,
    h.r_fixed, h.own, h.bessel, h.tangent, h.psd, h.diag, h.kernel, h.z_fixed, h.score, ?_⟩
  intro b F
  rcases F.eq_empty_or_nonempty with rfl | hf
  · simp only [Finset.empty_inter, Finset.sum_empty]
    exact mul_nonneg (by norm_num) (logdet_one_add_nonneg ((h.psd b).submatrix _))
  exact sub_nonneg.mp (hm b F hf)

omit [DecidableEq E] in
theorem Explicit.correlation [Fintype V] (h : P.Explicit σ U X) (b : B) (i j : V) :
    |X.K b i j| ≤ 1 := by
  classical
  let v (i : V) : V → ℝ := Pi.single i (1 : ℝ)
  have ha := (h.psd b).dotProduct_mulVec_nonneg (v i + v j)
  have hs := (h.psd b).dotProduct_mulVec_nonneg (v i - v j)
  have he : X.K b j i = X.K b i j := (h.psd b).1.apply i j
  simp only [star_trivial, v, mulVec_add, mulVec_sub, mulVec_single_one, add_dotProduct,
    sub_dotProduct, single_dotProduct, Pi.add_apply, Pi.sub_apply, one_mul,
    col_apply, h.diag, he] at ha hs
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem Explicit.r_bound (h : P.Explicit σ U X) (a : G) (e : E) (he : σ e = 1 ∨ σ e = -1) :
    |X.r a e| ≤ 2 * P.A := by
  have hA := P.A_pos
  by_cases hu : e ∈ U
  · have hq := Finset.single_le_sum (f := fun j => X.r a j ^ 2)
      (fun _ _ => sq_nonneg _) hu
    rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs]
    nlinarith only [hq, h.bessel a, sq_nonneg (X.u a),
      mul_le_mul_of_nonneg_left (h.c_box a).2 hA.le]
  rw [h.r_fixed a e hu, abs_mul, abs_of_nonneg (h.u_box a).1]
  rcases he with he | he <;> rw [he] <;> norm_num <;> linarith [(h.u_box a).2]

theorem Feasible.z_bound [Fintype V] (h : P.Feasible σ U X) (b : B) (e : E)
    (he : σ e = 1 ∨ σ e = -1) : |X.z b e| ≤ 8 := by
  by_cases hu : e ∈ U
  · have hi := h.entropy b {e}
    rw [Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hu), Finset.sum_singleton] at hi
    have ht := Clusters.logdet_le_trace ((h.psd b).submatrix (P.endpoints {e}))
    have hd : ((X.K b).submatrix (P.endpoints {e}) (P.endpoints {e})).trace = 2 := by
      simp [Matrix.trace, Matrix.diag_apply, h.diag]
    rw [← sq_le_sq₀ (abs_nonneg _) (by norm_num), sq_abs]
    linarith only [hi, ht, hd]
  rw [h.z_fixed b e hu, abs_mul]
  have hc := abs_le.mp (h.explicit.correlation b (P.left e) (P.right e))
  have hn : 0 ≤ 1 - P.read (X.K b) e := sub_nonneg.mpr hc.2
  rw [abs_of_nonneg hn, read]
  rcases he with he | he <;> rw [he] <;> norm_num <;> linarith

/-- Uniform coordinate bound before projecting onto the independent variables. -/
def Outer (P : Program V E G B) (X : Point V E G B) : Prop :=
  (∀ i j, 0 ≤ X.N i j ∧ X.N i j ≤ 2) ∧
  (∀ e, 0 ≤ X.s e ∧ X.s e ≤ 1) ∧
  (∀ a, 0 ≤ X.u a ∧ X.u a ≤ P.A) ∧
  (∀ a, 0 ≤ X.c a ∧ X.c a ≤ P.A) ∧
  (∀ a i j, 0 ≤ X.D a i j ∧ X.D a i j ≤ X.N i j) ∧
  (∀ a e, |X.r a e| ≤ 2*P.A) ∧ (∀ b i j, |X.K b i j| ≤ 1) ∧ (∀ b e, |X.z b e| ≤ 8)

variable [Fintype E] {P' : Program (E × Bool) E G B} {Y : Point (E × Bool) E G B}

theorem Feasible.outer (h : P'.Feasible σ U Y) (hd : P'.Data σ) : P'.Outer Y := by
  refine ⟨fun i j => ⟨h.semi.nn i j, h.diameter i j⟩,
    fun e => ⟨(h.score_box e).1, (le_min_iff.mp (h.score_box e).2).1.trans (hd.prizes e).2⟩,
    h.u_box, h.c_box, fun a i j => ⟨(h.sub a).nn _ _, ?_⟩,
    fun a e => h.explicit.r_bound a e (hd.sign e), h.explicit.correlation,
    fun b e => h.z_bound b e (hd.sign e)⟩
  exact sub_nonneg.mp ((h.residual a).nn i j)

/-- A rational bound whenever the data are rational. -/
def M (P : Program V E G B) := 1 + 3 * (Fintype.card E : ℝ) + 2 * P.C * P.path.card

omit [DecidableEq E] in
theorem one_le_M : 1 ≤ P.M := by
  have := P.coeff_nn
  unfold M
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)

omit [DecidableEq E] in
/-- Only the exact scalar constraints are required for the objective bound.
This also bounds the objective at a query accepted with a nonzero tolerance. -/
theorem Explicit.objective_bound (h : P.Explicit σ U X) (he : P.ε ≤ 1/16)
    (hp : ∀ e, P.p e ≤ 1) : |P.objective X.N X.s| ≤ P.M := by
  have hs : ∑ e, X.s e ≤ (Fintype.card E : ℝ) := by
    simpa using (Finset.sum_le_sum (s := Finset.univ)
      (fun e _ => (le_min_iff.mp (h.score_box e).2).1.trans (hp e)))
  have hn : ∑ e, P.read X.N e ≤ (Fintype.card E : ℝ) * 2 := by
    simpa [read] using (Finset.sum_le_sum (s := Finset.univ)
      (fun e _ => h.diameter (P.left e) (P.right e)))
  have ht : ∑ ij ∈ P.path, X.N ij.1 ij.2 ≤ (P.path.card : ℝ) * 2 := by
    simpa using (Finset.sum_le_sum (s := P.path)
      (fun ij _ => h.diameter ij.1 ij.2))
  have hs₀ := Finset.sum_nonneg (s := Finset.univ) (fun e _ => (h.score_box e).1)
  have hn₀ := Finset.sum_nonneg (s := Finset.univ)
    (fun e _ => h.semi.nn (P.left e) (P.right e))
  have ht₀ := Finset.sum_nonneg (s := P.path) (fun ij _ => h.semi.nn ij.1 ij.2)
  have hε := P.eps_pos
  have hC := P.coeff_nn
  have hcoeff : 1/2 + P.ε ≤ 1 := by linarith
  rw [abs_le, objective, M]
  unfold read at *
  constructor
  · linarith only [hs₀, mul_le_mul hcoeff hn hn₀ zero_le_one,
      mul_le_mul_of_nonneg_left ht hC, Nat.cast_nonneg (α := ℝ) (Fintype.card E)]
  · linarith only [hs, mul_nonneg (show 0 ≤ 1/2 + P.ε by positivity) hn₀,
      mul_nonneg hC ht₀, Nat.cast_nonneg (α := ℝ) (Fintype.card E),
      mul_nonneg hC (Nat.cast_nonneg (α := ℝ) P.path.card)]

end ThinTrees.Midpoint.Program
