module

public import ThinTrees.KSEncodeData
public import ThinTrees.EJInput

@[expose] public section

/-! # From the complex operator bound to real quadratic forms

The rational input is embedded in the complex matrices entry by entry.
Rank at most one is witnessed by a single generator for all columns.
The positive semidefinite order on real matrices is preserved by this
embedding. Thus any real upper bound on the variance is valid for the
complex signing machine, without supplying that bound to the machine.
-/

namespace ThinTrees.Discrepancy.KS
open Matrix Finset OAI.CurrentKS
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {s d : ℕ}

private lemma rank_cast (A : Matrix (Fin d) (Fin d) ℚ) (hr : A.rank ≤ 1) :
    (A.map (fun a => (a : ℂ))).rank ≤ 1 := by
  rw [← finrank_span_range_col] at hr
  obtain ⟨u,hu⟩ := finrank_le_one_iff.mp hr
  have col (j : Fin d) : ∃ c : ℚ, c • u.val = A.col j := by
    obtain ⟨c,hc⟩ := hu ⟨A.col j, Submodule.subset_span (Set.mem_range_self _)⟩
    exact ⟨c,congrArg Subtype.val hc⟩
  choose v hv using col
  have he : A.map (fun a => (a : ℂ)) =
      vecMulVec (fun i => (u.val i : ℂ)) (fun j => (v j : ℂ)) := by
    apply Matrix.ext
    intro i j
    have h := congrFun (hv j) i
    change v j * u.val i = A i j at h
    simp only [map_apply, vecMulVec_apply, ← h, Rat.cast_mul, mul_comm]
  rw [he]
  exact rank_vecMulVec_le _ _

theorem admissible (H : Fin s → Matrix (Fin d) (Fin d) ℚ)
    (hs : ∀ e, (H e).IsSymm) (hr : ∀ e, (H e).rank ≤ 1) :
    Admissible (input H) := by
  intro i
  change Fin s at i
  rw [input_matrix]
  refine ⟨?_,rank_cast _ (hr i)⟩
  apply (isHermitian_iff_isSymm.mpr (hs i)).map
  intro a
  simp

private abbrev embed : Matrix (Fin d) (Fin d) ℝ →+* Matrix (Fin d) (Fin d) ℂ :=
  Complex.ofRealHom.mapMatrix

private lemma embed_input (H : Fin s → Matrix (Fin d) (Fin d) ℚ) (i : Fin s) :
    (input H).matrix i = embed (asReal (H i)) := by
  rw [input_matrix]
  apply Matrix.ext
  intro j k
  change ((H i j k : ℚ) : ℂ) = ((H i j k : ℝ) : ℂ)
  simp

private lemma embed_smul (r : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    embed (r • A) = r • embed A := by
  apply Matrix.ext
  intro i j
  change ((r * A i j : ℝ) : ℂ) = r • (A i j : ℂ)
  simp

private lemma embed_psd {A : Matrix (Fin d) (Fin d) ℝ} (ha : A.PosSemidef) :
    0 ≤ embed A := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  have h : embed (star B) = star (embed B) := by
    apply Matrix.ext
    intro i j
    change ((star (B j i) : ℝ) : ℂ) = star (B j i : ℂ)
    simp
  rw [map_mul, h]
  exact star_mul_self_nonneg _

private lemma variance_le (H : Fin s → Matrix (Fin d) (Fin d) ℚ)
    (hs : ∀ e, (H e).IsSymm) {σ : ℝ} (hσ : 0 ≤ σ)
    (hv : ∀ y, y ⬝ᵥ (∑ e, asReal (H e) * asReal (H e)) *ᵥ y ≤ σ * (y ⬝ᵥ y)) :
    opNorm (variance (input H)) ≤ σ := by
  let S := ∑ e, asReal (H e) * asReal (H e)
  have hS : S.PosSemidef := by
    refine posSemidef_sum _ fun e _ => ?_
    have he : (asReal (H e))ᴴ = asReal (H e) := isHermitian_iff_isSymm.mpr ((hs e).map _)
    simpa only [he] using posSemidef_conjTranspose_mul_self (asReal (H e))
  have hu : (σ • 1 - S).PosSemidef := by
    apply PosSemidef.of_dotProduct_mulVec_nonneg
      ((isHermitian_one.smul (isSelfAdjoint_iff.mpr (star_trivial _))).sub hS.isHermitian)
    intro y
    simpa only [star_trivial,sub_mulVec,dotProduct_sub,smul_mulVec,one_mulVec,
      dotProduct_smul, smul_eq_mul, S, sub_nonneg] using hv y
  have eq : variance (input H) = embed S := by
    change (∑ e : Fin s, (input H).matrix e * (input H).matrix e) = _
    simp only [S,map_sum,map_mul,embed_input]
    rfl
  rw [eq]
  change ‖embed S‖ ≤ σ
  apply (CStarAlgebra.norm_le_iff_le_algebraMap _ hσ (embed_psd hS)).mpr
  have h := embed_psd hu
  rw [map_sub, embed_smul, map_one, sub_nonneg] at h
  rwa [Algebra.algebraMap_eq_smul_one]

private lemma real_quadratic {A : Matrix (Fin d) (Fin d) ℝ} (ha : A.IsHermitian)
    (y : Fin d → ℝ) :
    y ⬝ᵥ A *ᵥ y ≤ ‖embed A‖ * (y ⬝ᵥ y) := by
  have hc : (embed A).IsHermitian := by
    apply ha.map
    intro r
    simp
  have hu := IsSelfAdjoint.le_algebraMap_norm_self _ hc.isSelfAdjoint
  rw [Algebra.algebraMap_eq_smul_one, Matrix.le_iff, ← map_one embed, ← embed_smul,
    ← map_sub] at hu
  have q := hu.dotProduct_mulVec_nonneg (fun i => (y i : ℂ))
  have cast (B : Matrix (Fin d) (Fin d) ℝ) :
      star (fun i => (y i : ℂ)) ⬝ᵥ (embed B *ᵥ (fun i => (y i : ℂ))) =
        ((y ⬝ᵥ (B *ᵥ y) : ℝ) : ℂ) := by
    simp [embed, dotProduct, mulVec]
  rw [cast, Complex.zero_le_real, sub_mulVec, dotProduct_sub, sub_nonneg,
      smul_mulVec, one_mulVec, dotProduct_smul] at q
  exact q

/-- The single sequence of signs supplied by the machine works for every
valid real variance bound and every real test vector. -/
theorem bound (H : Fin s → Matrix (Fin d) (Fin d) ℚ)
    (hs : ∀ e, (H e).IsSymm) (_hr : ∀ e, (H e).rank ≤ 1)
    {w : List Bool} (hw : GoodOutput (input H) w) :
    w.length = s ∧
    ∀ σ : ℝ, 0 ≤ σ →
    (∀ y, y ⬝ᵥ (∑ e, asReal (H e) * asReal (H e)) *ᵥ y ≤ σ * (y ⬝ᵥ y)) →
    ∀ y, |y ⬝ᵥ (∑ e, (if w.getD e.val false then (1 : ℝ) else -1) • asReal (H e)) *ᵥ y| ≤
      40 * Real.sqrt σ * (y ⬝ᵥ y) := by
  refine ⟨hw.1, fun σ hσ hv y => ?_⟩
  let A := ∑ e, (if w.getD e.val false then (1 : ℝ) else -1) • asReal (H e)
  have ha : A.IsHermitian := by
    change Aᴴ = A
    unfold A
    rw [conjTranspose_sum]
    refine sum_congr rfl fun e _ => ?_
    have hh : (asReal (H e)).IsHermitian := isHermitian_iff_isSymm.mpr ((hs e).map _)
    exact hh.smul (isSelfAdjoint_iff.mpr (star_trivial _))
  have eq : signedSum (input H) w = embed A := by
    change (∑ e : Fin s, signValue (w.getD e.val false) • (input H).matrix e) = _
    simp only [A, map_sum, embed_input, embed_smul, signValue]
    rfl
  have hn : ‖embed A‖ ≤ 40 * Real.sqrt σ := by
    have hx := hw.2
    rw [eq] at hx
    exact hx.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (variance_le H hs hσ hv))
      (by norm_num))
  apply le_trans _ (mul_le_mul_of_nonneg_right hn (dot_nn y))
  refine abs_le.mpr ⟨?_, real_quadratic ha y⟩
  have hl := real_quadratic ha.neg y
  rw [map_neg, norm_neg, neg_mulVec, dotProduct_neg] at hl
  exact neg_le.mp hl

end
end ThinTrees.Discrepancy.KS
