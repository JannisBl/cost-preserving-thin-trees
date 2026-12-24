module

public import Mathlib

@[expose] public section

/-!
# Symmetric elimination over the rationals, Section 3.3

A negative pivot gives a coordinate witness. A zero pivot on a nonzero
row gives a two-coordinate witness with quadratic form exactly -1. At
a positive pivot a rank-one subtraction zeros its row and column, and
back substitution preserves the value of any negative quadratic form.
The matrix indices are retained so that the returned witness is always
a vector on the original index set.
-/

namespace ThinTrees.Optimization.Symmetric

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def basis (i : ι) : ι → ℚ := Pi.single i 1

def schur (A : Matrix ι ι ℚ) (i : ι) : Matrix ι ι ℚ :=
  A - (A i i)⁻¹ • vecMulVec (A.row i) (A.row i)

def lift (A : Matrix ι ι ℚ) (i : ι) (w : ι → ℚ) : ι → ℚ :=
  w - ((A *ᵥ w) i / A i i) • basis i

def offDiagonal (A : Matrix ι ι ℚ) (i j : ι) : ι → ℚ :=
  basis j - ((A j j + 1) / (2 * A i j)) • basis i

/-- The supplied ordering fixes all pivot and tie choices. No comparisons
of real numbers are performed. -/
def eliminate : List ι → Matrix ι ι ℚ → Option (ι → ℚ)
  | [], _ => none
  | i :: l, A =>
    if A i i < 0 then some (basis i)
    else if A i i = 0 then
      match l.find? (fun j => decide (A i j ≠ 0)) with
      | some j => some (offDiagonal A i j)
      | none => eliminate l A
    else (eliminate l (schur A i)).map (lift A i)

noncomputable section

def realMatrix (A : Matrix ι ι ℚ) : Matrix ι ι ℝ := A.map (fun a => (a:ℝ))

def realVector (w : ι → ℚ) : ι → ℝ := fun i => w i

variable {A : Matrix ι ι ℚ} {i j : ι}

omit [DecidableEq ι] in
theorem value_cast (A : Matrix ι ι ℚ) (v : ι → ℚ) :
    ((v ⬝ᵥ A *ᵥ v : ℚ) : ℝ) = realVector v ⬝ᵥ realMatrix A *ᵥ realVector v := by
  simp [realVector, realMatrix, Matrix.map_apply, Matrix.mulVec, dotProduct]

theorem basis_value (A : Matrix ι ι ℚ) (i : ι) : basis i ⬝ᵥ A *ᵥ basis i = A i i := by
  simp [basis]

theorem adjust (h : A.IsHermitian) (i : ι) (w : ι → ℚ) (c : ℚ) :
    (w - c • basis i) ⬝ᵥ A *ᵥ (w - c • basis i) =
      w ⬝ᵥ A *ᵥ w - 2 * c * (A *ᵥ w) i + c^2 * A i i := by
  have hx : w ⬝ᵥ A *ᵥ basis i = (A *ᵥ w) i := by
    simpa [basis] using h.star_dotProduct_mulVec_comm w (basis i)
  have hy : basis i ⬝ᵥ A *ᵥ w = (A *ᵥ w) i := by simp [basis]
  simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, hx, hy, basis_value]
  ring

theorem offDiagonal_value (h : A.IsHermitian) (hi : A i i = 0) (hij : A i j ≠ 0) :
    offDiagonal A i j ⬝ᵥ A *ᵥ offDiagonal A i j = -1 := by
  rw [offDiagonal, adjust h, basis_value, hi, mul_zero, add_zero]
  simp only [basis,Matrix.mulVec_single_one,Matrix.col_apply]
  field_simp
  ring

theorem lift_value (h : A.IsHermitian) (hi : A i i ≠ 0) (w : ι → ℚ) :
    lift A i w ⬝ᵥ A *ᵥ lift A i w = w ⬝ᵥ schur A i *ᵥ w := by
  have hx : w ⬝ᵥ A.row i = (A *ᵥ w) i := dotProduct_comm _ _
  have hy : A.row i ⬝ᵥ w = (A *ᵥ w) i := rfl
  rw [lift, adjust h, schur, Matrix.sub_mulVec, Matrix.smul_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, Matrix.vecMulVec_mulVec,
    dotProduct_smul, MulOpposite.smul_eq_mul_unop, hx, hy]
  simp only [MulOpposite.unop_op]
  field_simp
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem schur_symmetric (h : A.IsHermitian) (i : ι) : (schur A i).IsHermitian := by
  have hp := Matrix.posSemidef_vecMulVec_self_star (A.row i)
  rw [star_trivial] at hp
  exact h.sub (hp.isHermitian.smul (star_trivial _))

omit [Fintype ι] [DecidableEq ι] in
theorem restore_psd (hi : 0 < A i i) (hs : (realMatrix (schur A i)).PosSemidef) :
    (realMatrix A).PosSemidef := by
  let v := realVector (A.row i)
  have hp := Matrix.posSemidef_vecMulVec_self_star v
  rw [star_trivial] at hp
  have he : realMatrix A = realMatrix (schur A i) +
      ((A i i:ℝ)⁻¹) • vecMulVec v v := by
    ext j k
    simp [realMatrix,schur,Matrix.map_apply,Matrix.vecMulVec_apply,v,realVector]
  rw [he]
  exact hs.add (hp.smul (inv_nonneg.mpr (by exact_mod_cast hi.le)))

/-- Invariant after the preceding pivots. Every row outside the remaining
list vanishes, including every previously skipped zero row. -/
def Supported (l : List ι) (A : Matrix ι ι ℚ) := ∀ i, i ∉ l → ∀ j, A i j = 0

omit [Fintype ι] [DecidableEq ι] in
theorem Supported.schur {l : List ι} (hs : Supported (i::l) A)
    (h : A.IsHermitian) (hi : A i i ≠ 0) : Supported l (schur A i) := by
  intro j hj k
  by_cases hji : j = i
  · subst j
    simp only [Symmetric.schur, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply, Matrix.row_apply]
    field_simp
    ring
  have hz := hs j (by simp [hj,hji])
  have h₁ : A i j = 0 := by simpa using (h.apply j i).trans (hz i)
  simp [Symmetric.schur, Matrix.vecMulVec_apply, hz, h₁]

omit [Fintype ι] [DecidableEq ι] in
theorem Supported.skip {l : List ι} (hs : Supported (i::l) A)
    (h : A.IsHermitian) (hi : A i i = 0)
    (hfind : l.find? (fun j => decide (A i j ≠ 0)) = none) : Supported l A := by
  have hz (j) (hj : j ∉ l) (hji : j ≠ i) := hs j (by simp [hj,hji])
  intro j hj k
  by_cases hji : j = i
  · subst j
    by_cases hk : k ∈ l
    · simpa using List.find?_eq_none.mp hfind k hk
    by_cases hki : k = i
    · rwa [hki]
    simpa using (h.apply k i).trans (hz k hk hki i)
  exact hz j hj hji k

/-- The algorithm either accepts a matrix PSD over the reals or returns
an exact rational witness of strict negativity. -/
theorem eliminate_spec (l : List ι) (h : A.IsHermitian) (hs : Supported l A) :
    match eliminate l A with
    | none => (realMatrix A).PosSemidef
    | some v => v ⬝ᵥ A *ᵥ v < 0 := by
  induction l generalizing A with
  | nil =>
    have hz : A = 0 := by ext i j; exact hs i (by simp) j
    rw [hz, eliminate]
    have he : realMatrix (0 : Matrix ι ι ℚ) = 0 := by ext; simp [realMatrix]
    exact he.symm ▸ Matrix.PosSemidef.zero
  | cons i l ih =>
    rw [eliminate]
    by_cases hn : A i i < 0
    · rw [ite_eq_left hn]
      change basis i ⬝ᵥ A *ᵥ basis i < 0
      rwa [basis_value]
    rw [ite_eq_right hn]
    by_cases hi : A i i = 0
    · rw [ite_eq_left hi]
      cases hfind : l.find? (fun j => decide (A i j ≠ 0)) with
      | some j =>
        have hij : A i j ≠ 0 := by simpa using List.find?_some hfind
        change offDiagonal A i j ⬝ᵥ A *ᵥ offDiagonal A i j < 0
        rw [offDiagonal_value h hi hij]
        norm_num
      | none =>
        exact ih h (hs.skip h hi hfind)
    rw [ite_eq_right hi]
    have hp := ih (schur_symmetric h i) (hs.schur h hi)
    cases he : eliminate l (schur A i) with
    | none =>
      rw [he] at hp
      exact restore_psd (lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm hi)) hp
    | some v =>
      rw [he] at hp
      change lift A i v ⬝ᵥ A *ᵥ lift A i v < 0
      rw [lift_value h hi]
      exact hp

/-- The rank-one linear cut has rational coefficients. -/
def plane (v : ι → ℚ) : Matrix ι ι ℝ →ₗ[ℝ] ℝ where
  toFun M := realVector v ⬝ᵥ M *ᵥ realVector v
  map_add' := by simp [Matrix.add_mulVec, dotProduct_add]
  map_smul' := by simp [Matrix.smul_mulVec, dotProduct_smul]

omit [DecidableEq ι] in
theorem plane_coefficients (v : ι → ℚ) (M : Matrix ι ι ℝ) :
    plane v M = ∑ i, ∑ j, ((v i * v j : ℚ) : ℝ) * M i j := by
  simp only [plane, LinearMap.coe_mk, AddHom.coe_mk, realVector, Matrix.mulVec,
    dotProduct, Finset.mul_sum, Rat.cast_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

omit [DecidableEq ι] in
theorem plane_nonneg (v : ι → ℚ) {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    0 ≤ plane v M := by
  have hn := hM.dotProduct_mulVec_nonneg (realVector v)
  rw [star_trivial] at hn
  exact hn

theorem exists_negative {l : List ι} (hl : ∀ i, i ∈ l) (h : A.IsSymm)
    (hn : ¬(realMatrix A).PosSemidef) :
    ∃ v : ι → ℚ, eliminate l A = some v ∧ v ⬝ᵥ A *ᵥ v < 0 ∧
      plane v (realMatrix A) < 0 := by
  have hp := eliminate_spec l (Matrix.isHermitian_iff_isSymm.mpr h)
    (fun i hi => (hi (hl i)).elim)
  cases he : eliminate l A with
  | none => rw [he] at hp; exact (hn hp).elim
  | some v =>
    rw [he] at hp
    refine ⟨v, rfl, hp, ?_⟩
    change v ⬝ᵥ A *ᵥ v < 0 at hp
    change realVector v ⬝ᵥ realMatrix A *ᵥ realVector v < 0
    rw [← value_cast]
    exact_mod_cast hp

theorem none_iff {l : List ι} (hl : ∀ i, i ∈ l) (h : A.IsSymm) :
    eliminate l A = none ↔ (realMatrix A).PosSemidef := by
  have hp := eliminate_spec l (Matrix.isHermitian_iff_isSymm.mpr h)
    (fun i hi => (hi (hl i)).elim)
  cases he : eliminate l A with
  | none => rw [he] at hp; exact iff_of_true rfl hp
  | some v =>
    rw [he] at hp
    refine iff_of_false (by simp) fun hpsd => ?_
    have hn := plane_nonneg v hpsd
    change 0 ≤ realVector v ⬝ᵥ realMatrix A *ᵥ realVector v at hn
    rw [← value_cast] at hn
    exact (not_lt_of_ge (show 0 ≤ v ⬝ᵥ A *ᵥ v by exact_mod_cast hn)) hp

theorem separates {l : List ι} (hl : ∀ i, i ∈ l) (h : A.IsSymm)
    (hn : ¬(realMatrix A).PosSemidef) :
    ∃ v : ι → ℚ, eliminate l A = some v ∧ plane v (realMatrix A) < 0 ∧
      ∀ M : Matrix ι ι ℝ, M.PosSemidef → 0 ≤ plane v M := by
  obtain ⟨v, he, -, hv⟩ := exists_negative hl h hn
  exact ⟨v, he, hv, fun _ hM => plane_nonneg v hM⟩

end
end ThinTrees.Optimization.Symmetric
