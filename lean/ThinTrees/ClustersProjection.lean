module

public import ThinTrees.ClustersDet
@[expose] public section

/-!
# The representative span and the residual Gram matrix (Lemma 3.5)
-/

noncomputable section
namespace ThinTrees.Clusters

open Matrix
open scoped InnerProductSpace MatrixOrder

variable {ι X : Type*} [Fintype ι] [Fintype X]

/-- Use the columns of a square root factor of the correlation matrix. -/
lemma unit_vectors {K : Matrix ι ι ℝ} (hK : K.PosSemidef) (hd : ∀ i, K i i = 1) :
    ∃ v : ι → EuclideanSpace ℝ ι, K = gram ℝ v ∧ ∀ i, ‖v i‖ = 1 := by
  classical
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hK.nonneg
  let v : ι → EuclideanSpace ℝ ι := fun i ↦ WithLp.toLp 2 (fun j ↦ C j i)
  have hv : K = gram ℝ v := by
    rw [hC, star_eq_conjTranspose]
    ext i j
    simp [gram_apply, EuclideanSpace.inner_eq_star_dotProduct, v, Matrix.mul_apply, dotProduct,
      mul_comm]
  refine ⟨v, hv, fun i ↦ ?_⟩
  have he := hd i
  rw [hv, gram_apply, real_inner_self_eq_norm_sq] at he
  nlinarith [norm_nonneg (v i)]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Projecting onto a span of r representatives gives a Gram matrix of
rank at most r and a residual with trace at most δ per endpoint. -/
lemma projection {r : ℕ} {δ : ℝ} {v : X → H} (hv : ∀ i, ‖v i‖ = 1)
    (u : Fin r → H) (hnear : ∀ i, ∃ c, ‖v i - u c‖ ^ 2 ≤ δ) :
    ∃ B R : Matrix X X ℝ, gram ℝ v = B + R ∧ B.PosSemidef ∧ R.PosSemidef ∧
      B.rank ≤ r ∧ B.trace ≤ Fintype.card X ∧ R.trace ≤ Fintype.card X * δ := by
  classical
  let S := Submodule.span ℝ (Set.range u)
  have hs : Module.finrank ℝ S ≤ r := by
    refine (finrank_span_le_card _).trans ?_
    rw [Set.toFinset_card]
    exact (Fintype.card_range_le u).trans (Fintype.card_fin r).le
  let p : X → S := fun i ↦ S.orthogonalProjectionOnto (v i)
  let q : X → H := fun i ↦ v i - S.starProjection (v i)
  refine ⟨gram ℝ p, gram ℝ q, ?_, posSemidef_gram _ _, posSemidef_gram _ _, ?_, ?_, ?_⟩
  · ext i j
    have hq (k : X) : q k ∈ Sᗮ := Submodule.sub_starProjection_mem_orthogonal _
    have h1 := (S.mem_orthogonal _).mp (hq j) _ (p i).property
    have h2 := (S.mem_orthogonal' _).mp (hq i) _ (p j).property
    have he (k : X) : v k = (p k : H) + q k := by
      simp [q, p]
    rw [gram_apply, he i, he j, inner_add_left, inner_add_right, inner_add_right, h1, h2,
      add_zero, zero_add]
    rfl
  · rw [gram_eq_conjTranspose_mul (stdOrthonormalBasis ℝ S), rank_conjTranspose_mul_self]
    exact (rank_le_card_height _).trans ((Fintype.card_fin _).le.trans hs)
  · calc
      _ = ∑ i, ‖p i‖ ^ 2 := by simp [trace]
      _ ≤ ∑ _i : X, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hp : ‖p i‖ ≤ 1 := (S.norm_orthogonalProjectionOnto_apply_le (v i)).trans (hv i).le
        nlinarith [norm_nonneg (p i)]
      _ = _ := by simp
  · calc
      _ = ∑ i, ‖q i‖ ^ 2 := by simp [trace]
      _ ≤ ∑ _i : X, δ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        obtain ⟨c, hc⟩ := hnear i
        have hu : u c ∈ S := Submodule.subset_span (Set.mem_range_self c)
        have h : ‖q i‖ ≤ ‖v i - u c‖ := by
          dsimp [q]
          rw [Submodule.starProjection_minimal]
          exact ciInf_le ⟨0, by rintro _ ⟨x, rfl⟩; exact norm_nonneg _⟩ (⟨u c, hu⟩ : S)
        exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans hc
      _ = _ := by simp

/-- Determinant bound for the principal submatrix of any covered endpoint set.
The representatives may be positions outside the selected set. -/
lemma covered_logdet [DecidableEq X] {K : Matrix ι ι ℝ} (hK : K.PosSemidef)
    (hd : ∀ i, K i i = 1) (pos : X → ι) {r : ℕ} (hr : 1 ≤ r)
    (rep : Fin r → ι) {δ : ℝ} (hc : ∀ i, ∃ c, 1 - K (pos i) (rep c) ≤ δ) :
    Real.log (1 + K.submatrix pos pos).det ≤
      r * Real.log (1 + (Fintype.card X : ℝ) / r) + Fintype.card X * (2 * δ) := by
  obtain ⟨v, rfl, hv⟩ := unit_vectors hK hd
  have hn (i : X) : ∃ c, ‖(v ∘ pos) i - (v ∘ rep) c‖ ^ 2 ≤ 2 * δ := by
    obtain ⟨c, hc'⟩ := hc i
    refine ⟨c, ?_⟩
    rw [gram_apply] at hc'
    simp only [Function.comp_apply, norm_sub_sq_real, hv]
    linarith
  obtain ⟨B, R, hBR, hB, hR, hrk, hb, ht⟩ :=
    projection (v := v ∘ pos) (fun i ↦ hv (pos i)) (v ∘ rep) hn
  rw [submatrix_gram, hBR]
  obtain ⟨h1, h2⟩ := logdet_tangent hB hR
  have hr' : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r from hr)
  exact h1.trans (add_le_add (logdet_rank hB hr' (by exact_mod_cast hrk) hb) (h2.trans ht))

end ThinTrees.Clusters
