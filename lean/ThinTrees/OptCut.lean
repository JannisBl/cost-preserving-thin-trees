module

public import ThinTrees.OptPrecision

@[expose] public section

/-! # Central cuts for the explicit tests of Lemma 3.6 -/

noncomputable section
namespace ThinTrees.Midpoint.Program

variable {V E G B : Type*}
  {P : Program V E G B} {σ : E → ℝ} {U : Finset E}
  {X Y : Point V E G B} {β : ℝ}

def AffineTest (f : Point V E G B → ℝ) : Prop :=
  ∀ (Y Z : Point V E G B) (a b : ℝ), a+b=1 → f (mix a b Y Z) = a*f Y + b*f Z

private theorem square_support (x y : ℝ) : 2*x*y - x^2 ≤ y^2 := by
  linarith only [sq_nonneg (x-y)]

def besselPlane (P : Program V E G B) (U : Finset E) (X : Point V E G B) (i : G)
    (Y : Point V E G B) : ℝ :=
  2*P.A*Y.c i - (2*X.u i*Y.u i - X.u i^2) -
    (∑ e ∈ U, (2*X.r i e*Y.r i e - X.r i e^2))/2

def tangentPlane (P : Program V E G B) (X : Point V E G B) (i j : G) (e : E)
    (Y : Point V E G B) : ℝ :=
  P.q j * Y.c i + P.read (Y.D i) (P.edge j) - P.psi Y j -
    P.q j / (2*P.A) * (2*(X.r i e - X.r j e)*(Y.r i e - Y.r j e) -
      (X.r i e - X.r j e)^2)

variable [Fintype E] [DecidableEq E]

/-- A cut through the query that strictly separates every point of the exact
threshold set. The functional need only be evaluated on the affine slice. -/
def Cut (P : Program V E G B) (σ : E → ℝ) (U : Finset E) (β : ℝ)
    (X : Point V E G B) : Prop :=
  ∃ f, AffineTest f ∧ ∀ Y, P.Feasible σ U Y → β ≤ P.objective Y.N Y.s → f X < f Y

namespace NoCut

variable (hn : ¬P.Cut σ U β X)
include hn

theorem valid (f : Point V E G B → ℝ) (ha : AffineTest f)
    (hs : ∀ Y, P.Feasible σ U Y → β ≤ P.objective Y.N Y.s → 0 ≤ f Y) : 0 ≤ f X := by
  by_contra! h
  exact hn ⟨f, ha, fun Y hy hb => h.trans_le (hs Y hy hb)⟩

theorem linear (f g : Point V E G B → ℝ) (ha : AffineTest (fun Y => g Y - f Y))
    (hs : ∀ Y, P.Feasible σ U Y → f Y ≤ g Y) : f X ≤ g X :=
  sub_nonneg.mp (valid hn _ ha (fun Y h _ => sub_nonneg.mpr (hs Y h)))

theorem objective : β ≤ P.objective X.N X.s := by
  by_contra! h
  exact hn ⟨fun Y => P.objective Y.N Y.s, fun _ _ _ _ _ => mix_objective _ _ _ _ _,
    fun _ _ hy => h.trans_le hy⟩

theorem bessel (i : G) :
    X.u i ^ 2 + (∑ e ∈ U, X.r i e ^ 2) / 2 ≤ 2 * P.A * X.c i := by
  have hs : 0 ≤ P.besselPlane U X i X := by
    apply valid hn (P.besselPlane U X i)
    · intro Y Z a b hab
      have hsum : (∑ e ∈ U,
          (2*X.r i e*(a*Y.r i e + b*Z.r i e) - X.r i e^2)) =
          a * (∑ e ∈ U, (2*X.r i e*Y.r i e - X.r i e^2)) +
          b * (∑ e ∈ U, (2*X.r i e*Z.r i e - X.r i e^2)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro e _
        linarith only [congrArg (fun t => t * X.r i e ^ 2) hab]
      simp only [besselPlane, mix, hsum]
      linarith only [congrArg (fun t => t * X.u i ^ 2) hab]
    · intro Y hy _
      have hsum := Finset.sum_le_sum (s := U)
        (fun e _ => square_support (X.r i e) (Y.r i e))
      unfold besselPlane
      linarith only [hsum, square_support (X.u i) (Y.u i), hy.bessel i]
  unfold besselPlane at hs
  have he (x : ℝ) : 2*x*x - x^2 = x^2 := by ring
  simp only [he] at hs
  linarith only [hs]

theorem tangent (i j : G) (hij : P.edge i ≠ P.edge j) (e : E) :
    P.q j / (2 * P.A) * (X.r i e - X.r j e)^2 ≤
      P.q j * X.c i + P.read (X.D i) (P.edge j) - P.psi X j := by
  have hs : 0 ≤ P.tangentPlane X i j e X := by
    apply valid hn (P.tangentPlane X i j e)
    · intro Y Z a b hab
      simp only [tangentPlane, mix, psi, read, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      linarith only [congrArg (fun t => t * (P.q j / (2*P.A)) * (X.r i e - X.r j e)^2) hab]
    · intro Y hy _
      have hq := div_nonneg (P.grid_pos j).le (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) P.A_pos.le)
      unfold tangentPlane
      exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left (square_support _ _) hq).trans
        (hy.tangent i j hij e))
  unfold tangentPlane at hs
  linarith only [hs]

theorem psd [Fintype V] (hs : P.Slice σ U X) (j : B) : (X.K j).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hs.K_symm j)
  intro v
  apply valid hn (fun Y => star v ⬝ᵥ (Y.K j).mulVec v)
  · intro Y Z a b _
    simp [mix, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul]
  exact fun _ hy _ => (hy.psd j).dotProduct_mulVec_nonneg _

theorem semi (f : Point V E G B → Matrix V V ℝ)
    (hs : ∀ i j, f X i j = f X j i) (hd : ∀ i, f X i i = 0)
    (ha : ∀ Y Z a b, f (mix a b Y Z) = a • f Y + b • f Z)
    (hf : ∀ Y, P.Feasible σ U Y → Semi (f Y)) : Semi (f X) where
  symm := hs
  diag := hd
  nn i j := by
    apply valid hn (fun Y => f Y i j) _ (fun _ hy _ => (hf _ hy).nn _ _)
    intro Y Z a b _
    dsimp only
    rw [ha]
    rfl
  tri i j k := by
    apply linear hn (fun Y => f Y i k) (fun Y => f Y i j + f Y j k) _
      (fun _ hy => (hf _ hy).tri _ _ _)
    intro Y Z a b _
    simp only [ha, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring

theorem explicit [Fintype V] (hs : P.Slice σ U X) : P.Explicit σ U X where
  semi := semi hn Point.N hs.N_symm hs.N_diag (fun _ _ _ _ => rfl) (fun _ hy => hy.semi)
  diameter i j := linear hn (fun Y => Y.N i j) (fun _ => 2)
    (by intro Y Z a b hab; simp only [mix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        linarith only [hab])
    (fun _ hy => hy.diameter i j)
  score_box e := by
    refine ⟨valid hn (fun Y => Y.s e) (fun _ _ _ _ _ => rfl)
      (fun _ hy _ => (hy.score_box e).1), le_min ?_ ?_⟩
    · apply linear hn (fun Y => Y.s e) (fun _ => P.p e) _
        (fun _ hy => (le_min_iff.mp (hy.score_box e).2).1)
      intro Y Z a b hab
      simp only [mix]
      linarith only [congrArg (fun t => t*P.p e) hab]
    · apply linear hn (fun Y => Y.s e) (fun Y => P.read Y.N e) _
        (fun _ hy => (le_min_iff.mp (hy.score_box e).2).2)
      intro Y Z a b _
      simp only [mix, read, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
  sub i := semi hn (fun Y => Y.D i) (hs.D_symm i) (hs.D_diag i)
    (fun _ _ _ _ => rfl) (fun _ hy => hy.sub _)
  residual i := by
    apply semi hn (fun Y => Y.N - Y.D i) _ _ _ (fun _ hy => hy.residual _)
    · intro t u
      simp only [Matrix.sub_apply, hs.N_symm t u, hs.D_symm i t u]
    · intro t
      simp [hs.N_diag, hs.D_diag]
    · intro Y Z a b
      simp only [mix]
      module
  u_box i := by
    refine ⟨valid hn (fun Y => Y.u i) (fun _ _ _ _ _ => rfl)
      (fun _ hy _ => (hy.u_box i).1), ?_⟩
    apply linear hn (fun Y => Y.u i) (fun _ => P.A) _ (fun _ hy => (hy.u_box i).2)
    intro Y Z a b hab
    simp only [mix]
    linarith only [congrArg (fun t => t*P.A) hab]
  c_box i := by
    refine ⟨valid hn (fun Y => Y.c i) (fun _ _ _ _ _ => rfl)
      (fun _ hy _ => (hy.c_box i).1), ?_⟩
    apply linear hn (fun Y => Y.c i) (fun _ => P.A) _ (fun _ hy => (hy.c_box i).2)
    intro Y Z a b hab
    simp only [mix]
    linarith only [congrArg (fun t => t*P.A) hab]
  qc i := by
    apply linear hn (fun Y => P.q i * Y.c i) (fun Y => P.read Y.N (P.edge i) / 2) _
      (fun _ hy => hy.qc _)
    intro Y Z a b _
    simp only [mix, read, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  psi_le i := by
    apply linear hn (fun Y => P.psi Y i) (fun Y => P.read Y.N (P.edge i)) _
      (fun _ hy => hy.psi_le _)
    intro Y Z a b _
    simp only [mix, psi, read, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  r_fixed := hs.r_fixed
  own i := by
    apply linear hn (fun Y => 2 * Y.s (P.edge i) - P.read Y.N (P.edge i))
      (fun Y => P.q i * Y.r i (P.edge i)) _ (fun _ hy => hy.own _)
    intro Y Z a b _
    simp only [mix, read, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  bessel := bessel hn
  tangent := tangent hn
  psd := psd hn hs
  diag := hs.K_diag
  kernel j i k hik := by
    apply linear hn (fun Y => 1 - Y.K j i k) (fun Y => P.t j * Y.N i k) _
      (fun _ hy => hy.kernel j i k hik)
    intro Y Z a b hab
    simp only [mix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linarith only [hab]
  z_fixed := hs.z_fixed
  score j e he := by
    apply linear hn (fun Y => P.t j * ((2 - P.ε/2)*Y.s e - P.read Y.N e)) (fun Y => Y.z j e)
      _ (fun _ hy => hy.score j e he)
    intro Y Z a b _
    simp only [mix, read, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring

end NoCut
end ThinTrees.Midpoint.Program
