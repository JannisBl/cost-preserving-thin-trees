module

public import Mathlib

@[expose] public section

/-!
# Cauchy–Binet for weighted sums of rank-one matrices

Expanding the determinant one column at a time, all terms choosing
the same label twice vanish. Grouping by the set of chosen labels
contributes the square of the corresponding minor times its weight.
-/

noncomputable section
namespace ThinTrees.Frame
open Matrix Finset

variable {I E : Type*} [Fintype I] [DecidableEq I] [DecidableEq E]

def form (a : E → I → ℝ) (w : E → ℝ) (T : Finset E) : Matrix I I ℝ :=
  ∑ e ∈ T, w e • vecMulVec (a e) (a e)

def cols (a : E → I → ℝ) (f : I → E) : Matrix I I ℝ := of fun i j ↦ a (f j) i

section
variable [Fintype E] (a : E → I → ℝ) (w : E → ℝ)

private def term (f : I → E) : ℝ :=
  (cols a f).det * ∏ i, w (f i) * a (f i) i

private lemma expand (T : Finset E) :
    (form a w T).det = ∑ f : I → E with Function.Injective f ∧ univ.image f ⊆ T,
      term a w f := by
  classical
  let s := Fintype.piFinset (fun _ : I ↦ T)
  have hexp : (form a w T).det = ∑ f ∈ s, term a w f := by
    simp only [form, det_apply', Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply,
      prod_univ_sum, mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun f _ ↦ ?_
    rw [term, det_apply', Finset.sum_mul]
    refine sum_congr rfl fun σ _ ↦ ?_
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun i _ ↦ ?_
    simp only [cols, of_apply]
    ring
  rw [hexp]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro f hf
    simp only [s, Fintype.mem_piFinset]
    intro i
    exact (mem_filter.mp hf).2.2 (mem_image_of_mem f (mem_univ i))
  intro f hf h
  have hsub : univ.image f ⊆ T := by
    intro e he
    obtain ⟨i, _, rfl⟩ := mem_image.mp he
    exact (Fintype.mem_piFinset.mp hf) i
  have hni : ¬ Function.Injective f := fun hin ↦
    h (mem_filter.mpr ⟨mem_univ _, hin, hsub⟩)
  unfold Function.Injective at hni
  push Not at hni
  obtain ⟨i, j, he, hij⟩ := hni
  rw [term, det_zero_of_column_eq hij (by intro k; simp [cols, he]), zero_mul]

theorem cauchy_binet :
    (form a w univ).det =
      ∑ T ∈ powersetCard (Fintype.card I) (univ : Finset E), (form a w T).det := by
  classical
  let s := (univ : Finset (I → E)).filter Function.Injective
  let g : (I → E) → Finset E := fun f ↦ univ.image f
  have hh (f) (hf : f ∈ s) : (g f).card = Fintype.card I :=
    (card_image_of_injective _ (mem_filter.mp hf).2).trans card_univ
  have hm : ∀ f ∈ s, g f ∈ powersetCard (Fintype.card I) (univ : Finset E) :=
    fun f hf ↦ mem_powersetCard.mpr ⟨subset_univ _, hh f hf⟩
  rw [expand]
  simp only [Finset.subset_univ, and_true]
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun T hT ↦ ?_
  rw [expand]
  apply sum_congr _ (fun _ _ ↦ rfl)
  ext f
  simp only [s, mem_filter, mem_univ, true_and]
  exact and_congr_right fun hi ↦
    ⟨fun he ↦ subset_of_eq he, fun hs ↦ eq_of_subset_of_card_le hs
      (by rw [(mem_powersetCard.mp hT).2, card_image_of_injective _ hi, card_univ])⟩

end

omit [DecidableEq E] in
/-- Each summand of Cauchy–Binet. The equivalence fixes an arbitrary
enumeration of the columns. -/
theorem minor (a : E → I → ℝ) (w : E → ℝ) (T : Finset E) (f : I ≃ T) :
    (form a w T).det = (∏ e ∈ T, w e) * (cols a (fun i ↦ f i)).det ^ 2 := by
  let M := cols a (fun i ↦ f i)
  have he : form a w T = (of fun i j ↦ w (f j) * M i j) * Mᵀ := by
    ext i j
    rw [form, Matrix.sum_apply, Matrix.mul_apply, sum_subtype T (by exact fun _ ↦ Iff.rfl)]
    symm
    refine Fintype.sum_equiv f _ _ fun k ↦ ?_
    simp only [of_apply, transpose_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, M,
      cols, mul_assoc]
  rw [he, det_mul, det_transpose, det_mul_row]
  have hw : ∏ i, w (f i) = ∏ e ∈ T, w e := by
    rw [prod_subtype T (by exact fun _ ↦ Iff.rfl)]
    exact Fintype.prod_equiv f _ _ fun _ ↦ rfl
  rw [hw, sq, mul_assoc]

end ThinTrees.Frame
