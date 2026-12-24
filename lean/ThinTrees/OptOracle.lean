module

public import ThinTrees.OptCut
public import ThinTrees.IntegerOracle

@[expose] public section

/-! # Central cuts from the integer entropy queries -/

noncomputable section
namespace ThinTrees.Midpoint.Program

open Matrix

variable {V E G B : Type*} [DecidableEq E]
  {P : Program V E G B} {σ : E → ℝ} {U : Finset E}
  {X Y : Point V E G B} {β : ℝ}

/-- Only the linear part of the tangent plane is needed for a central cut.
In particular, its coefficients do not depend on evaluating the logarithm. -/
def entropyPlane (P : Program V E G B) (U : Finset E) (X : Point V E G B) (j : B)
    (F : Finset E) (Y : Point V E G B) : ℝ :=
  let i := P.endpoints F
  16 * ((1 + (X.K j).submatrix i i)⁻¹ * (Y.K j).submatrix i i).trace -
    2 * ∑ e ∈ F ∩ U, X.z j e * Y.z j e

theorem entropyPlane_affine (j : B) (F : Finset E) : AffineTest (P.entropyPlane U X j F) := by
  intro Y Z a b _
  have he : (∑ e ∈ F ∩ U, X.z j e * (a * Y.z j e + b * Z.z j e)) =
      a * (∑ e ∈ F ∩ U, X.z j e * Y.z j e) + b * (∑ e ∈ F ∩ U, X.z j e * Z.z j e) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    ring
  simp only [entropyPlane, mix, Matrix.submatrix_add, Matrix.submatrix_smul,
    Pi.add_apply, Pi.smul_apply, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add,
    Matrix.trace_smul, smul_eq_mul, he]
  ring

theorem entropyPlane_support (hx : P.Explicit σ U X) (hy : P.Explicit σ U Y) (j : B)
    (F : Finset E) :
    P.margin U Y j F ≤ P.margin U X j F + P.entropyPlane U X j F Y - P.entropyPlane U X j F X := by
  have hp := Optimization.logdet_support
    (PosDef.one.add_posSemidef ((hx.psd j).submatrix (P.endpoints F)))
    (PosDef.one.add_posSemidef ((hy.psd j).submatrix (P.endpoints F)))
  rw [add_sub_add_left_eq_sub, Matrix.mul_sub, Matrix.trace_sub] at hp
  have hs : 2 * (∑ e ∈ F ∩ U, X.z j e * Y.z j e) - (∑ e ∈ F ∩ U, X.z j e ^ 2)
      ≤ ∑ e ∈ F ∩ U, Y.z j e ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun e _ => by linarith only [sq_nonneg (X.z j e - Y.z j e)]
  simp only [margin, entropyPlane, ← sq]
  linarith only [hp, hs]

theorem entropy_cut [Fintype E] (hx : P.Explicit σ U X) (j : B) {F : Finset E}
    (hf : P.margin U X j F < 0) : P.Cut σ U β X := by
  refine ⟨P.entropyPlane U X j F, entropyPlane_affine _ _, fun Y hy _ => ?_⟩
  linarith only [hy.margin j F, entropyPlane_support hx hy.explicit j F, hf]

variable {P' : Program (E × Bool) E G B} {X' : Point (E × Bool) E G B}

/-- Converting between paired positions in the program and the product set in
the integer entropy oracle is a simultaneous row and column permutation. -/
theorem Data.margin_eq (hd : P'.Data σ) (U : Finset E) (X : Point (E × Bool) E G B)
    (j : B) (F : Finset E) : P'.margin U X j F = Schur.slack (X.K j) (X.z j) U F := by
  let S := F ×ˢ (Finset.univ : Finset Bool)
  let e : (↥F × Bool) ≃ ↥S :=
    { toFun := fun i => ⟨(i.1.val, !i.2), Finset.mem_product.mpr ⟨i.1.property, Finset.mem_univ _⟩⟩
      invFun := fun i => (⟨i.val.1, (Finset.mem_product.mp i.property).1⟩, !i.val.2)
      left_inv := by intro i; simp
      right_inv := by intro i; simp }
  have hi : P'.endpoints F = (fun i : ↥S => i.val) ∘ e := by
    funext i
    rcases i with ⟨i, b⟩
    cases b <;> simp [endpoints, hd.left, hd.right, e]
  have hinj : Function.Injective (P'.endpoints F) := by
    rw [hi]
    exact Subtype.val_injective.comp e.injective
  unfold margin Schur.slack Schur.logdet
  rw [← Matrix.det_submatrix_equiv_self e]
  unfold Schur.block
  rw [Matrix.submatrix_submatrix, ← hi]
  simp only [Matrix.submatrix_add, Pi.add_apply, Matrix.submatrix_one _ hinj]

/-- Only K and z enter the integer entropy oracle. -/
def RationalBins (X : Point (E × Bool) E G B) : Prop :=
  ∀ j, ∃ (K : Matrix (E × Bool) (E × Bool) ℚ) (z : E → ℚ),
    X.K j = Optimization.realMatrix K ∧ X.z j = fun e => (z e : ℝ)

/-- Interface of the integer submodular minimization theorem used in the paper. -/
def Minimizer (E : Type*) [DecidableEq E] (minimize : (Finset E → ℤ) → Finset E) : Prop :=
  ∀ g : Finset E → ℤ, (∀ X Y, g (X ∪ Y) + g (X ∩ Y) ≤ g X + g Y) →
    ∀ Y, g (minimize g) ≤ g Y

variable [Fintype E]

def Reply (P : Program (E × Bool) E G B) (σ : E → ℝ) (U : Finset E) (β ω : ℝ)
    (X : Point (E × Bool) E G B) : Prop :=
  P.Cut σ U β X ∨ (P.Explicit σ U X ∧ β ≤ P.objective X.N X.s ∧ ∀ j F, -ω ≤ P.margin U X j F)

/-- Soundness of weak separation at every rational ellipsoid query. -/
theorem Data.rational_separation (hd : P'.Data σ)
    {minimize : (Finset E → ℤ) → Finset E} (hmin : Minimizer E minimize)
    {ω : ℚ} (hω : 0 < ω) (hs : P'.Slice σ U X') (hr : RationalBins X') :
    P'.Reply σ U β ω X' := by
  by_cases hc : P'.Cut σ U β X'
  · exact Or.inl hc
  have hx := NoCut.explicit hc hs
  refine Or.inr ⟨hx, NoCut.objective hc, fun j F => ?_⟩
  obtain ⟨K, z, he, he'⟩ := hr j
  have hk := hx.psd j
  rw [he] at hk
  let h := ω / (16 * ((Fintype.card E : ℚ)+1)^2)
  let a := Optimization.integerScore K z U h
  let H := minimize (Optimization.rounded a)
  obtain ⟨hsub, hquery⟩ := Optimization.rational_query K z U h hk hω rfl
  obtain ⟨hbad,hgood⟩ := hquery H (hmin _ hsub)
  rcases lt_or_ge (h * (a H : ℚ)) (-2*h) with hlt | hge
  · exfalso
    apply hc
    apply entropy_cut hx j (F := H)
    rw [hd.margin_eq, he, he']
    exact hbad hlt
  · rw [hd.margin_eq, he, he']
    exact hgood hge F

end ThinTrees.Midpoint.Program
