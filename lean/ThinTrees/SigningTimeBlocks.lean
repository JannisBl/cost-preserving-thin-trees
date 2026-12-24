module

public import ThinTrees.SigningTime

@[expose] public section

/-! # One rational signing for both inequalities

Use exactly one call to the rank-one solver on the concatenated
coordinates. The returned set controls the original cuts and all
quotient partition counts simultaneously.
-/

noncomputable section
namespace ThinTrees.Discrepancy
open ThinTrees.Frame Finset

variable {E D U V : Type} [Fintype E] [Fintype D] [Fintype U] [Fintype V]
  {b : ℕ} {α β : ℝ}

theorem Signer.exact (S : Signer E D) (X : E → D → Expr) (hb : 1 ≤ b)
    (hα : 0 ≤ α)
    (hv : ∀ y, ∑ e, (exactVec X e ⬝ᵥ y)^2 ≤ y ⬝ᵥ y)
    (hsize : ∀ e, exactVec X e ⬝ᵥ exactVec X e ≤ α) :
    discrepancy (exactVec X) (S.run (query X b)) (error α (1/(b:ℝ)^2)) := by
  let v := exactVec X
  let q := query X b
  let δ := 1 / (b:ℝ)^2
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨hq,herr⟩ := query_spec hb hv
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
  let plus := S.run q
  have hp := S.spec q ((α+δ)*(1+δ)) ⟨by positivity,hvar⟩
  intro y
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


def simultaneous (A : E → U → Expr) (B : E → V → Expr) (e : E) (i : U ⊕ V) : Expr :=
  (Sum.elim (A e) (B e) i).scale

omit [Fintype E] [Fintype U] [Fintype V] in
theorem simultaneous_eq (A : E → U → Expr) (B : E → V → Expr) :
    exactVec (simultaneous A B) = blocks (exactVec A) (exactVec B) := by
  ext e i
  cases i <;> simp [exactVec,simultaneous,blocks,Expr.scale_value]

omit [Fintype E] [Fintype U] [Fintype V] in
theorem simultaneous_small {A : E → U → Expr} {B : E → V → Expr}
    {k : ℕ} (ha : ∀ e i, (A e i).small k) (hb : ∀ e i, (B e i).small k)
    (e : E) (i : U ⊕ V) : (simultaneous A B e i).small (k+2) := by
  apply Expr.scale_small
  cases i with
  | inl i => exact ha e i
  | inr i => exact hb e i

theorem Signer.joint [DecidableEq E] (S : Signer E (U ⊕ V)) {A : E → U → Expr} {B : E → V → Expr}
    (hb : 1 ≤ b) (hα : 0 ≤ α)
    (ha : ∀ y, ∑ e, (exactVec A e ⬝ᵥ y)^2 ≤ y ⬝ᵥ y)
    (hu : ∀ y, ∑ e, (exactVec B e ⬝ᵥ y)^2 = y ⬝ᵥ y)
    (hsize : ∀ e, exactVec A e ⬝ᵥ exactVec A e + exactVec B e ⬝ᵥ exactVec B e ≤ 2 * α)
    (hlen : ∀ e, exactVec B e ⬝ᵥ exactVec B e ≤ β) :
    let plus := S.run (query (simultaneous A B) b)
    let η := error α (1/(b:ℝ)^2)
    (∀ y, ∑ e ∈ plus, (exactVec A e ⬝ᵥ y)^2 ≤
        (∑ e, (exactVec A e ⬝ᵥ y)^2)/2 + η * (y ⬝ᵥ y)) ∧
    ∀ F : Finset E, ∀ k : ℕ, Module.finrank ℝ
        (Submodule.span ℝ (exactVec B '' {e | e ∉ F})) + k ≤ Fintype.card V →
        (1/2 - η) * k ≤ β * (F ∩ plus).card := by
  let a := exactVec A
  let u := exactVec B
  have hplus := S.exact (simultaneous A B) hb hα
    (by rw [simultaneous_eq]; exact blocks_bound ha hu)
    (by rw [simultaneous_eq]; exact fun e => blocks_length e (hsize e))
  rw [simultaneous_eq] at hplus
  refine ⟨fun y => ?_,fun _ _ hr => projected_trace ?_ hlen hr⟩
  · let z : U ⊕ V → ℝ := Sum.elim y 0
    have h1 := (abs_le.mp (hplus z)).2
    have hz : z ⬝ᵥ z = y ⬝ᵥ y := by simp [z, dotProduct, Fintype.sum_sum_type]
    have he (e) : (blocks (exactVec A) (exactVec B) e ⬝ᵥ z)^2 = (exactVec A e ⬝ᵥ y)^2 / 2 := by
      rw [blocks_dot, scaled_sq]
      change (a e ⬝ᵥ y + u e ⬝ᵥ 0)^2 / 2 = _
      simp [a,u]
    simp only [he, ← Finset.sum_div, hz] at h1
    linarith
  · intro y
    let z : U ⊕ V → ℝ := Sum.elim 0 y
    have h1 := (abs_le.mp (hplus z)).1
    have hz : z ⬝ᵥ z = y ⬝ᵥ y := by simp [z, dotProduct, Fintype.sum_sum_type]
    have he (e) : (blocks (exactVec A) (exactVec B) e ⬝ᵥ z)^2 = (exactVec B e ⬝ᵥ y)^2 / 2 := by
      rw [blocks_dot, scaled_sq]
      change (a e ⬝ᵥ 0 + u e ⬝ᵥ y)^2 / 2 = _
      simp [a,u]
    simp only [he, ← Finset.sum_div, hz, hu y] at h1
    linarith

end ThinTrees.Discrepancy
