module

public import ThinTrees.MidpointDeletion
public import ThinTrees.Perturb

@[expose] public section

/-! # Grounding the deletion SDP of Section 3.1 -/

noncomputable section
namespace ThinTrees.Midpoint.SDP

open Matrix

variable {V E G B : Type*} [Fintype V] [DecidableEq V]

/-- Store the grounded matrix with a zero row and column at g. This does
not change the relative Frobenius distances in the affine space. -/
def unit (g i : V) : V → ℝ := if i = g then 0 else Pi.single i 1

def ground (g : V) (q : Form V) : Matrix V V ℝ :=
  ∑ ij, q ij • vecMulVec (unit g ij.1 - unit g ij.2) (unit g ij.1 - unit g ij.2)

def zeroAt (g : V) (x : V → ℝ) : V → ℝ := fun i => if i = g then 0 else x i

theorem ground_symmetric (g : V) (q : Form V) : (ground g q).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  simp only [ground, Matrix.conjTranspose_apply, star_trivial, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

private theorem dot_unit (g i : V) (x : V → ℝ) : unit g i ⬝ᵥ x = zeroAt g x i := by
  unfold unit zeroAt
  split <;> simp

theorem ground_test (g : V) (q : Form V) (x : V → ℝ) :
    x ⬝ᵥ (ground g q) *ᵥ x = test (zeroAt g x) q := by
  simp only [ground, Matrix.sum_mulVec, dotProduct_sum, test, LinearMap.coe_mk,
    AddHom.coe_mk, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro ij _
  rw [vecMulVec_mulVec, dotProduct_smul, sub_dotProduct, dot_unit, dot_unit,
    dotProduct_sub, dotProduct_comm x, dotProduct_comm x, dot_unit, dot_unit]
  simp [sq, MulOpposite.smul_eq_mul_unop]

theorem ground_test_of_zero (g : V) (q : Form V) {x : V → ℝ} (hx : x g = 0) :
    x ⬝ᵥ (ground g q) *ᵥ x = test x q := by
  rw [ground_test, show zeroAt g x = x by
    funext i
    by_cases h : i = g <;> simp [zeroAt, h, hx]]

omit [DecidableEq V] in
theorem cone_of_ground (g : V) (q : Form V) (h : ∀ x : V → ℝ, x g = 0 → 0 ≤ test x q) :
    q ∈ cone V := by
  intro x
  let y := fun i => x i - x g
  have he : test x q = test y q := by simp [test, y]
  rw [he]
  exact h y (sub_self _)

theorem ground_psd (g : V) {q : Form V} (hq : q ∈ cone V) : (ground g q).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (ground_symmetric _ _)
  intro x
  rw [star_trivial, ground_test]
  exact hq _

/-- Pairing the grounded matrix with I + 11ᵀ. -/
def pairing (g : V) : Form V →ₗ[ℝ] ℝ :=
  (∑ i, test (zeroAt g (Pi.single i 1))) + test (zeroAt g (fun _ => 1))

theorem pairing_eq (g : V) (q : Form V) :
    pairing g q = (ground g q).trace + test (zeroAt g (fun _ => 1)) q := by
  simp only [pairing, LinearMap.add_apply, LinearMap.sum_apply, Matrix.trace,
    Matrix.diag_apply, ← ground_test, Matrix.mulVec_single_one, single_dotProduct,
    Matrix.col_apply, one_mul]

theorem pairing_pair (g i j : V) : pairing g (pair i j) = if i = j then 0 else 2 := by
  simp only [pairing, LinearMap.add_apply, LinearMap.sum_apply, test_pair]
  by_cases hij : i = j
  · simp [hij]
  have hs : ∀ k, (zeroAt g (Pi.single k 1) i - zeroAt g (Pi.single k 1) j)^2 =
      (if k = i then if i = g then (0:ℝ) else 1 else 0) +
      (if k = j then if j = g then (0:ℝ) else 1 else 0) := by
    intro k
    by_cases hki : k = i
    · subst k
      by_cases hi : i = g <;> simp [zeroAt, Pi.single_apply, hij, Ne.symm hij, hi]; grind
    by_cases hkj : k = j
    · subst k
      by_cases hj : j = g <;> simp [zeroAt, Pi.single_apply, hij, Ne.symm hij, hj]; grind
    simp [zeroAt, hki, hkj, Ne.symm hki, Ne.symm hkj]
  simp only [hs, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    ite_eq_right hij]
  unfold zeroAt
  split_ifs <;> norm_num; grind

abbrev Triple (V : Type*) := V × V × V

def Distinct (t : Triple V) := t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2

instance (t : Triple V) : Decidable (Distinct t) := by unfold Distinct; infer_instance

theorem pairing_triangle (g : V) {t : Triple V} (ht : Distinct t) :
    pairing g (triangle t) = 2 := by
  simp [triangle, pairing_pair, ht.1, ht.2.1, ht.2.2]

def clip (α : Alphas V) : Alphas V := fun t => if Distinct t then α t else 0

theorem clip_test (α : Alphas V) (ha : 0 ≤ α) (x : V → ℝ) (t : Triple V) :
    clip α t * test x (triangle t) ≤ α t * test x (triangle t) := by
  unfold clip
  split
  · exact le_rfl
  rename_i hn
  rw [zero_mul]
  apply mul_nonneg (ha _)
  simp only [triangle, map_add, map_sub, test_pair]
  unfold Distinct at hn
  by_cases h : t.1 = t.2.1
  · simp [h]
  by_cases h' : t.2.1 = t.2.2
  · simp [h']
  have h'' : t.1 = t.2.2 := by tauto
  rw [h'']
  simp
  positivity

end ThinTrees.Midpoint.SDP
