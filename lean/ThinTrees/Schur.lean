module

public import Mathlib

@[expose] public section

/-! # Diminishing marginal gains for principal log determinants (§3.3)
Adding one position multiplies the determinant by a Schur complement.
The old coordinates minimizing the quadratic form may be padded by
zeros when the old set grows. -/

noncomputable section
namespace ThinTrees.Schur

open Matrix
variable {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) (s : Finset ι) (e : ι)

def block : Matrix s s ℝ := A.submatrix Subtype.val Subtype.val
def column : s → ℝ := fun i => A i e
def gain : ℝ := A e e - column A s e ⬝ᵥ (block A s)⁻¹ *ᵥ column A s e
def logdet : ℝ := Real.log (block A s).det

omit [DecidableEq ι] in
theorem block_pos (h : A.PosDef) : (block A s).PosDef := h.submatrix Subtype.val_injective

private def addIndex (he : e ∉ s) : (s ⊕ Unit) ≃ ↥(insert e s) where
  toFun := Sum.elim (fun i => ⟨i, Finset.mem_insert_of_mem i.property⟩)
    (fun _ => ⟨e, Finset.mem_insert_self _ _⟩)
  invFun := fun i => if h : i.val ∈ s then .inl ⟨i,h⟩ else .inr ()
  left_inv := by
    rintro (i | u)
    · simp [i.property]
    · simp [he]
  right_inv := by
    intro i
    dsimp
    split
    · rfl
    · rename_i hi
      exact Subtype.ext ((Finset.mem_insert.mp i.property).resolve_right hi).symm

theorem det_insert (h : A.PosDef) (he : e ∉ s) :
    (block A (insert e s)).det = (block A s).det * gain A s e := by
  let σ := addIndex s e he
  let X : Matrix s Unit ℝ := Matrix.of fun i _ => A i e
  let Y : Matrix Unit s ℝ := Matrix.of fun _ i => A i e
  let Z : Matrix Unit Unit ℝ := Matrix.of fun _ _ => A e e
  have heq : (block A (insert e s)).submatrix σ σ = fromBlocks (block A s) X Y Z := by
    ext i j
    cases i <;> cases j
    · rfl
    · rfl
    · exact h.1.isSymm.apply _ _
    · rfl
  let _ := (block_pos A s h).isUnit.invertible
  rw [← det_submatrix_equiv_self σ, heq, det_fromBlocks₁₁, det_unique (n := Unit), invOf_eq_nonsing_inv,
    Matrix.mul_assoc]
  simp [gain, column, Matrix.mul_apply, dotProduct, mulVec, X, Y, Z]

private theorem symmetric_dot {I : Type*} [Fintype I] {M : Matrix I I ℝ}
    (h : M.PosDef) (x y : I → ℝ) : x ⬝ᵥ M *ᵥ y = y ⬝ᵥ M *ᵥ x := by
  have hs : x ᵥ* M = M *ᵥ x := by
    ext i
    simp only [vecMul, mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by rw [h.1.isSymm.apply j i, mul_comm]
  rw [dotProduct_mulVec, hs, dotProduct_comm]

def test (x : ι → ℝ) := A e e - 2 * ∑ i ∈ s, A i e * x i +
  ∑ i ∈ s, x i * ∑ j ∈ s, A i j * x j

omit [DecidableEq ι] in
theorem test_eq (x : ι → ℝ) :
    test A s e x = A e e - 2 * column A s e ⬝ᵥ (fun i => x i.val) +
      (fun i : s => x i.val) ⬝ᵥ block A s *ᵥ (fun i => x i.val) := by
  simp only [test, dotProduct, mulVec, block, Matrix.submatrix_apply, column,
    ← Finset.attach_eq_univ]
  rw [Finset.sum_attach s (fun i => A i e * x i)]
  have hh (i : ι) := Finset.sum_attach s (fun j => A i j * x j)
  simp_rw [hh]
  rw [Finset.sum_attach s (fun i => x i * ∑ j ∈ s, A i j * x j)]

theorem minimum (h : A.PosDef) (x : ι → ℝ) : gain A s e ≤ test A s e x := by
  let b := column A s e
  let M := block A s
  let y := M⁻¹ *ᵥ b
  let z : s → ℝ := fun i => x i.val
  have hp := block_pos A s h
  have hy : M *ᵥ y = b := by
    unfold y
    rw [mulVec_mulVec, mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hp.det_pos.ne'), one_mulVec]
  have hq := hp.posSemidef.dotProduct_mulVec_nonneg (z-y)
  change 0 ≤ star (z-y) ⬝ᵥ M *ᵥ (z-y) at hq
  rw [star_trivial, mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    symmetric_dot hp y z, hy, dotProduct_comm z b, dotProduct_comm y b] at hq
  rw [test_eq]
  change A e e - b ⬝ᵥ y ≤ A e e - 2 * b ⬝ᵥ z + z ⬝ᵥ M *ᵥ z
  linarith

theorem attained (h : A.PosDef) :
    ∃ x : ι → ℝ, (∀ i ∉ s, x i = 0) ∧ test A s e x = gain A s e := by
  let b := column A s e
  let M := block A s
  let y := M⁻¹ *ᵥ b
  let x := fun i => if hi : i ∈ s then y ⟨i,hi⟩ else 0
  have hx : (fun i : s => x i.val) = y := by ext i; simp [x,i.property]
  have hy : M *ᵥ y = b := by
    unfold y
    rw [mulVec_mulVec, mul_nonsing_inv M
      (isUnit_iff_ne_zero.mpr (block_pos A s h).det_pos.ne'), one_mulVec]
  refine ⟨x, fun i hi => by simp [x,hi], ?_⟩
  rw [test_eq, hx]
  change A e e - 2 * b ⬝ᵥ y + y ⬝ᵥ M *ᵥ y = A e e - b ⬝ᵥ y
  rw [hy, dotProduct_comm y b]
  ring

theorem diminishing (h : A.PosDef) {t : Finset ι} (hst : s ⊆ t) (he : e ∉ t) :
    logdet A (insert e t) - logdet A t ≤ logdet A (insert e s) - logdet A s := by
  obtain ⟨x,hx,ht⟩ := attained A s e h
  have hpad : test A s e x = test A t e x := by
    unfold test
    have hh (g : ι → ℝ) : (∑ i ∈ s, g i * x i) = ∑ i ∈ t, g i * x i :=
      Finset.sum_subset hst fun i _ hi => by rw [hx i hi,mul_zero]
    rw [hh (fun i => A i e)]
    simp_rw [hh (fun j => A _ j)]
    exact congrArg (_ + ·) (Finset.sum_subset hst fun i _ hi => by rw [hx i hi,zero_mul])
  have hg := minimum A t e h x
  rw [← hpad, ht] at hg
  have hlog (u : Finset ι) (hu : e ∉ u) :
      logdet A (insert e u) - logdet A u = Real.log (gain A u e) ∧ 0 < gain A u e := by
    have hd := (block_pos A u h).det_pos
    have hp := (block_pos A (insert e u) h).det_pos
    rw [det_insert A u e h hu] at hp
    have hg' := pos_of_mul_pos_right hp hd.le
    refine ⟨?_,hg'⟩
    rw [logdet, logdet, det_insert A u e h hu, Real.log_mul hd.ne' hg'.ne']
    ring
  rw [(hlog t he).1, (hlog s (fun h => he (hst h))).1]
  exact Real.log_le_log (hlog t he).2 hg


/-- Hadamard–Fischer in logarithmic form. -/
theorem submodular (h : A.PosDef) (t : Finset ι) :
    logdet A (s ∪ t) + logdet A (s ∩ t) ≤ logdet A s + logdet A t := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hst : s ⊆ t
    · rw [Finset.union_eq_right.mpr hst, Finset.inter_eq_left.mpr hst, add_comm]
    obtain ⟨i,hi,hit⟩ := Finset.not_subset.mp hst
    have hprev := ih (s.erase i) (Finset.erase_ssubset hi)
    have hstep := diminishing A (s.erase i) i h
      (show s.erase i ⊆ s.erase i ∪ t from Finset.subset_union_left)
      (by simp [hit])
    rw [Finset.insert_erase hi, show insert i (s.erase i ∪ t) = s ∪ t by
      ext; simp; grind] at hstep
    rw [show s.erase i ∩ t = s ∩ t by ext; simp; grind] at hprev
    linarith only [hprev,hstep]

variable {E : Type*} [DecidableEq E]

def slack (K : Matrix (E × Bool) (E × Bool) ℝ) (z : E → ℝ) (U F : Finset E) :=
  16 * logdet (1 + K) (F ×ˢ (Finset.univ : Finset Bool)) - ∑ e ∈ F ∩ U, (z e)^2

theorem slack_submodular {K : Matrix (E × Bool) (E × Bool) ℝ} (hk : K.PosSemidef)
    (z : E → ℝ) (U F G : Finset E) :
    slack K z U (F ∪ G) + slack K z U (F ∩ G) ≤ slack K z U F + slack K z U G := by
  let L := fun X : Finset E => X ×ˢ (Finset.univ : Finset Bool)
  have h := submodular (1+K) (L F) (PosDef.one.add_posSemidef hk) (L G)
  rw [show L F ∪ L G = L (F ∪ G) by ext; simp [L],
      show L F ∩ L G = L (F ∩ G) by ext; simp [L]] at h
  have hsum := Finset.sum_union_inter (s₁ := F ∩ U) (s₂ := G ∩ U) (f := fun i => z i ^ 2)
  rw [show (F ∩ U) ∪ (G ∩ U) = (F ∪ G) ∩ U by ext; simp; tauto,
      show (F ∩ U) ∩ (G ∩ U) = (F ∩ G) ∩ U by ext; simp] at hsum
  unfold L at h
  unfold slack
  linarith only [h, hsum]

end ThinTrees.Schur
