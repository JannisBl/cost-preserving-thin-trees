module

public import ThinTrees.DiscrepancyApprox

@[expose] public section

/-!
# Joint signing in the original graph and the quotients
-/

noncomputable section
namespace ThinTrees.Discrepancy
open Finset

variable {E D : Type} [Fintype E] [Fintype D]

lemma sum_error (f g : E → ℝ) :
    ∑ e, f e ≤ ∑ e, g e + ∑ e, |f e - g e| := by
  rw [← sum_add_distrib]
  exact sum_le_sum fun e _ ↦ by linarith [le_abs_self (f e - g e)]

lemma signed_error (s : Finset E) (f g : E → ℝ) :
    |(2 * (∑ e ∈ s, f e) - ∑ e, f e) - (2 * (∑ e ∈ s, g e) - ∑ e, g e)| ≤
      ∑ e, |f e - g e| := by
  classical
  let d := fun e ↦ f e - g e
  have he : (2 * (∑ e ∈ s, f e) - ∑ e, f e) - (2 * (∑ e ∈ s, g e) - ∑ e, g e) =
      ∑ e, if e ∈ s then d e else -d e := by
    calc
      _ = 2 * (∑ e ∈ s, d e) - ∑ e, d e := by
        simp only [d, sum_sub_distrib]
        ring
      _ = _ := by
        rw [← show univ.filter (fun e ↦ e ∈ s) = s by ext; simp, sum_filter,
          Finset.mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun e _ ↦ by simp; split <;> ring
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ ↦ ?_)
  split <;> simp only [abs_neg, d, le_refl]

/-- The signing estimate after rational approximation. -/
lemma signed (ej : EJ) {δ α : ℝ} (hδ : 0 < δ) (hα : 0 ≤ α)
    {v : E → D → ℝ} (hv : ∀ y, ∑ e, (v e ⬝ᵥ y)^2 ≤ y ⬝ᵥ y)
    (hsize : ∀ e, v e ⬝ᵥ v e ≤ α) (hrad : ∀ e i, Frame.Radical (v e i)) :
    ∃ plus : Finset E, ∀ y,
      |2 * (∑ e ∈ plus, (v e ⬝ᵥ y)^2) - ∑ e, (v e ⬝ᵥ y)^2| ≤
        error α δ * (y ⬝ᵥ y) := by
  obtain ⟨q, hq, herr⟩ := approximate hδ hv hrad
  let z : E → D → ℝ := fun e i ↦ q e i
  have hsq (y) : ∑ e, (z e ⬝ᵥ y)^2 ≤ (1+δ) * (y ⬝ᵥ y) := by
    rw [add_mul, one_mul]
    exact (sum_error _ _).trans (add_le_add (hv y) (herr y))
  have hvar (y) : ∑ e, (z e ⬝ᵥ z e) * (z e ⬝ᵥ y)^2 ≤ (α + δ) * (1 + δ) * (y ⬝ᵥ y) := by
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hsq y) (by positivity : 0 ≤ α + δ))
    rw [Finset.mul_sum]
    refine sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact (hq e).trans (by gcongr; exact hsize e)
  obtain ⟨plus, hp⟩ := ej E D q ((α+δ)*(1+δ)) (by positivity) hvar
  refine ⟨plus, fun y ↦ ?_⟩
  have hh := (signed_error plus (fun e ↦ (z e ⬝ᵥ y)^2) (fun e ↦ (v e ⬝ᵥ y)^2)).trans (herr y)
  rw [abs_sub_comm] at hh
  change |2 * (∑ e ∈ plus, (v e ⬝ᵥ y)^2) - ∑ e, (v e ⬝ᵥ y)^2| ≤ _
  unfold error
  rw [add_mul, add_comm]
  have hab := abs_sub_le
    (2 * (∑ e ∈ plus, (v e ⬝ᵥ y)^2) - ∑ e, (v e ⬝ᵥ y)^2)
    (2 * (∑ e ∈ plus, (z e ⬝ᵥ y)^2) - ∑ e, (z e ⬝ᵥ y)^2) 0
  rw [sub_zero, sub_zero] at hab
  exact hab.trans (add_le_add hh (hp y))

variable {U V : Type} [Fintype U] [Fintype V]
  {a : E → U → ℝ} {u : E → V → ℝ} {α δ : ℝ}

def scaled (x : ℝ) := (Real.sqrt 2)⁻¹ * x
def blocks (a : E → U → ℝ) (u : E → V → ℝ) (e : E) : U ⊕ V → ℝ :=
  (Real.sqrt 2)⁻¹ • Sum.elim (a e) (u e)

lemma scaled_sq (x : ℝ) : (scaled x)^2 = x^2 / 2 := by
  rw [scaled, mul_pow, inv_pow, Real.sq_sqrt (by norm_num)]
  ring

omit [Fintype E] in
lemma blocks_dot (e : E) (y : U ⊕ V → ℝ) :
    blocks a u e ⬝ᵥ y = scaled (a e ⬝ᵥ (y ∘ Sum.inl) + u e ⬝ᵥ (y ∘ Sum.inr)) := by
  rw [blocks, smul_dotProduct, smul_eq_mul, dotProduct, Fintype.sum_sum_type]
  rfl

lemma blocks_bound
    (ha : ∀ y, ∑ e, (a e ⬝ᵥ y)^2 ≤ y ⬝ᵥ y)
    (hu : ∀ y, ∑ e, (u e ⬝ᵥ y)^2 = y ⬝ᵥ y) (y : U ⊕ V → ℝ) :
    ∑ e, (blocks a u e ⬝ᵥ y)^2 ≤ y ⬝ᵥ y := by
  let v := y ∘ Sum.inl
  let w := y ∘ Sum.inr
  calc
    _ ≤ ∑ e, ((a e ⬝ᵥ v)^2 + (u e ⬝ᵥ w)^2) := by
      refine sum_le_sum fun e _ ↦ ?_
      rw [blocks_dot, scaled_sq]
      nlinarith only [sq_nonneg (a e ⬝ᵥ v - u e ⬝ᵥ w)]
    _ ≤ v ⬝ᵥ v + w ⬝ᵥ w := by rw [sum_add_distrib, hu]; exact add_le_add_left (ha v) _
    _ = _ := by simp [dotProduct, Fintype.sum_sum_type, v, w]

omit [Fintype E] in
lemma blocks_length (e : E) (h : a e ⬝ᵥ a e + u e ⬝ᵥ u e ≤ 2 * α) :
    blocks a u e ⬝ᵥ blocks a u e ≤ α := by
  rw [blocks, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
    inv_pow, Real.sq_sqrt (by norm_num), dotProduct, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  unfold dotProduct at h
  linarith

/-- Restrict a single signing to the two coordinate blocks. -/
theorem two_blocks (ej : EJ) (hδ : 0 < δ) (hα : 0 ≤ α)
    (ha : ∀ y, ∑ e, (a e ⬝ᵥ y)^2 ≤ y ⬝ᵥ y)
    (hu : ∀ y, ∑ e, (u e ⬝ᵥ y)^2 = y ⬝ᵥ y)
    (hsize : ∀ e, a e ⬝ᵥ a e + u e ⬝ᵥ u e ≤ 2 * α)
    (hra : ∀ e i, Frame.Radical (a e i)) (hru : ∀ e i, Frame.Radical (u e i)) :
    ∃ plus : Finset E, (∀ y, ∑ e ∈ plus, (a e ⬝ᵥ y)^2 ≤
        (∑ e, (a e ⬝ᵥ y)^2)/2 + error α δ * (y ⬝ᵥ y)) ∧
      (∀ y, (1/2 - error α δ) * (y ⬝ᵥ y) ≤ ∑ e ∈ plus, (u e ⬝ᵥ y)^2) := by
  have hrad (e) (i) : Frame.Radical (blocks a u e i) := by
    cases i with
    | inl i => exact (hra e i).scaled
    | inr i => exact (hru e i).scaled
  obtain ⟨plus, hplus⟩ := signed ej hδ hα (blocks_bound ha hu)
    (fun e ↦ blocks_length e (hsize e)) hrad
  refine ⟨plus, fun y ↦ ?_, fun y ↦ ?_⟩
  · let z : U ⊕ V → ℝ := Sum.elim y 0
    have h1 := (abs_le.mp (hplus z)).2
    have hz : z ⬝ᵥ z = y ⬝ᵥ y := by simp [z, dotProduct, Fintype.sum_sum_type]
    have he (e) : (blocks a u e ⬝ᵥ z)^2 = (a e ⬝ᵥ y)^2 / 2 := by
      rw [blocks_dot, scaled_sq]
      change (a e ⬝ᵥ y + u e ⬝ᵥ 0)^2 / 2 = _
      simp
    simp only [he, ← Finset.sum_div, hz] at h1
    linarith
  · let z : U ⊕ V → ℝ := Sum.elim 0 y
    have h1 := (abs_le.mp (hplus z)).1
    have hz : z ⬝ᵥ z = y ⬝ᵥ y := by simp [z, dotProduct, Fintype.sum_sum_type]
    have he (e) : (blocks a u e ⬝ᵥ z)^2 = (u e ⬝ᵥ y)^2 / 2 := by
      rw [blocks_dot, scaled_sq]
      change (a e ⬝ᵥ 0 + u e ⬝ᵥ y)^2 / 2 = _
      simp
    simp only [he, ← Finset.sum_div, hz, hu y] at h1
    linarith

end ThinTrees.Discrepancy
