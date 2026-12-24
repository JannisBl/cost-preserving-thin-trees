module

public import ThinTrees.Radical

@[expose] public section

/-!
# Precision in the simultaneous matrix signing

Use the rational rank-one specialization of the cited discrepancy theorem.
The bound on the sum of squares of the matrices is expressed by testing
on all vectors, since (vvᵀ)² = (vᵀv) vvᵀ. We bound the effect of rational
coordinate errors before applying the theorem and again after taking signs.
-/

noncomputable section
namespace ThinTrees.Discrepancy

open Finset

/-- The rank-one estimate used in Section 2, in Rayleigh quotient form.
The linked algorithm proves this with the OpenAI constant 40. -/
def EJ : Prop :=
  ∀ (E D : Type) [Fintype E] [Fintype D] (q : E → D → ℚ) (σ : ℝ), 0 ≤ σ →
    let v : E → D → ℝ := fun e i ↦ q e i
    (∀ y, ∑ e, (v e ⬝ᵥ v e) * (v e ⬝ᵥ y)^2 ≤ σ * (y ⬝ᵥ y)) →
    ∃ plus : Finset E, ∀ y,
      |2 * (∑ e ∈ plus, (v e ⬝ᵥ y)^2) - ∑ e, (v e ⬝ᵥ y)^2| ≤
        40 * Real.sqrt σ * (y ⬝ᵥ y)

def error (α δ : ℝ) : ℝ := 40 * Real.sqrt ((α + δ) * (1 + δ)) + δ

variable {E D : Type} [Fintype E] [Fintype D]

lemma dot_nn (y : D → ℝ) : 0 ≤ y ⬝ᵥ y :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

lemma dot_sq (x y : D → ℝ) : (x ⬝ᵥ y)^2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  simpa only [dotProduct, sq] using sum_mul_sq_le_sq_mul_sq univ x y

lemma perturb {x z : D → ℝ} {τ : ℝ} (ht : 0 < τ) (ht' : τ ≤ 1)
    (hx : x ⬝ᵥ x ≤ 1) (hz : (z-x) ⬝ᵥ (z-x) ≤ τ^2) :
    z ⬝ᵥ z ≤ x ⬝ᵥ x + 3 * τ ∧
      ∀ y, |(z ⬝ᵥ y)^2 - (x ⬝ᵥ y)^2| ≤ 3 * τ * (y ⬝ᵥ y) := by
  have ht2 : τ^2 ≤ τ := by nlinarith
  constructor
  · have he : (z-x) ⬝ᵥ x ≤ τ := by
      have ha : ((z-x) ⬝ᵥ x)^2 ≤ τ^2 :=
        (dot_sq _ _).trans ((mul_le_mul hz hx (dot_nn _) (sq_nonneg _)).trans (mul_one _).le)
      exact (le_abs_self _).trans (sq_le_sq.mp ha |>.trans (abs_of_pos ht).le)
    rw [sub_dotProduct] at he
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm x z] at hz
    linarith
  intro y
  have hy := dot_nn y
  have ha : ((z-x) ⬝ᵥ y)^2 ≤ τ^2 * (y ⬝ᵥ y) :=
    (dot_sq _ _).trans (mul_le_mul_of_nonneg_right hz hy)
  have hb : (x ⬝ᵥ y)^2 ≤ y ⬝ᵥ y :=
    (dot_sq _ _).trans (mul_le_of_le_one_left hy hx)
  have hc : |((z-x) ⬝ᵥ y) * (x ⬝ᵥ y)| ≤ τ * (y ⬝ᵥ y) := by
    rw [← abs_of_nonneg (mul_nonneg ht.le hy), ← sq_le_sq, mul_pow, mul_pow, sq (y ⬝ᵥ y),
      ← mul_assoc]
    exact mul_le_mul ha hb (sq_nonneg _) (mul_nonneg (sq_nonneg _) hy)
  rw [sub_dotProduct] at ha hc
  obtain ⟨hl, hu⟩ := abs_le.mp hc
  refine abs_le.mpr ⟨?_, ?_⟩
  · nlinarith only [hl, sq_nonneg (z ⬝ᵥ y - x ⬝ᵥ y), mul_nonneg ht.le hy]
  · linarith only [hu, ha, mul_le_mul_of_nonneg_right ht2 hy]

/-- The coordinate precision from the paper, with δ in place of b⁻².
The same approximants work for all test vectors. -/
lemma approximate {v : E → D → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hv : ∀ y, ∑ e, (v e ⬝ᵥ y)^2 ≤ y ⬝ᵥ y) (hrad : ∀ e i, Frame.Radical (v e i)) :
    ∃ q : E → D → ℚ, let z : E → D → ℝ := fun e i ↦ q e i
    (∀ e, z e ⬝ᵥ z e ≤ v e ⬝ᵥ v e + δ) ∧
    (∀ y, ∑ e, |(z e ⬝ᵥ y)^2 - (v e ⬝ᵥ y)^2| ≤ δ * (y ⬝ᵥ y)) := by
  let n := (Fintype.card E : ℝ)
  let d := (Fintype.card D : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hd : 0 ≤ d := Nat.cast_nonneg _
  let τ := min 1 (δ / (100 * (1+n)))
  have ht : 0 < τ := by unfold τ; positivity
  have ht' : τ ≤ 1 := min_le_left _ _
  have he : 100 * (1+n) * τ ≤ δ := by
    rw [mul_comm, ← le_div_iff₀ (by positivity)]
    exact min_le_right _ _
  have hunit (e) : v e ⬝ᵥ v e ≤ 1 := by
    have hh : (v e ⬝ᵥ v e)^2 ≤ v e ⬝ᵥ v e :=
      (single_le_sum (f := fun i ↦ (v i ⬝ᵥ v e)^2)
        (fun _ _ ↦ sq_nonneg _) (mem_univ e)).trans (hv _)
    nlinarith
  have ha : ∀ e i, ∃ q : ℚ, |(q : ℝ) - v e i| ≤ τ / (1+d) := by
    intro e i
    have hi : v e i ^ 2 ≤ v e ⬝ᵥ v e := by
      rw [sq]
      exact single_le_sum (f := fun j => v e j * v e j)
        (fun _ _ => mul_self_nonneg _) (mem_univ i)
    obtain ⟨a,r,_,_,hc⟩ := (hrad e i).bisection (by linarith only [hi,hunit e])
      (by positivity : 0 < τ / (1+d))
    exact ⟨_,hc⟩
  choose q hq using ha
  let z : E → D → ℝ := fun e i ↦ q e i
  have hpert (e : E) : z e ⬝ᵥ z e ≤ v e ⬝ᵥ v e + 3 * τ ∧
      ∀ y, |(z e ⬝ᵥ y)^2 - (v e ⬝ᵥ y)^2| ≤ 3 * τ * (y ⬝ᵥ y) := by
    apply perturb ht ht'
    · exact hunit e
    · calc
        _ ≤ ∑ _i : D, (τ / (1+d))^2 := by
          refine sum_le_sum fun i _ ↦ ?_
          rw [← sq, sq_le_sq, abs_of_pos (show 0 < τ / (1+d) by positivity)]
          exact hq e i
        _ = d * (τ / (1+d))^2 := by simp [d]
        _ ≤ τ^2 := by
          field_simp
          nlinarith
  have hm : 0 ≤ n * τ := mul_nonneg hn ht.le
  refine ⟨q, fun e ↦ (hpert e).1.trans (by linarith only [he, ht, hm]), fun y ↦ ?_⟩
  calc
    _ ≤ ∑ _e : E, 3 * τ * (y ⬝ᵥ y) := sum_le_sum fun e _ ↦ (hpert e).2 y
    _ = (n * (3 * τ)) * (y ⬝ᵥ y) := by simp [n, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [he, ht, hm]) (dot_nn y)

end ThinTrees.Discrepancy
