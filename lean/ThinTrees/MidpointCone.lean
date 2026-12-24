module

public import ThinTrees.MidpointData

@[expose] public section

/-! # Pair coordinates for the deletion SDP and its dual

A pair contributes its squared potential difference. The cone of nonnegative
quadratic forms in these coordinates is the PSD cone after grounding a position.
A linear functional nonnegative on this cone therefore gives squared Euclidean
distances. We construct the Gram matrix by grounding at an arbitrary position.
-/

noncomputable section
namespace ThinTrees.Midpoint.SDP

open Matrix
open scoped MatrixOrder

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev Form (V : Type*) := V × V → ℝ

def pair (i j : V) : Form V := Pi.single (i,j) 1

def triangle (t : V × V × V) : Form V :=
  pair t.1 t.2.1 + pair t.2.1 t.2.2 - pair t.1 t.2.2

def test (x : V → ℝ) : Form V →ₗ[ℝ] ℝ where
  toFun q := ∑ ij, q ij * (x ij.1 - x ij.2) ^ 2
  map_add' q r := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' t q := by simp [Finset.mul_sum, mul_assoc]

@[simp] theorem test_pair (x : V → ℝ) (i j : V) : test x (pair i j) = (x i - x j) ^ 2 := by
  simp [test, pair, Pi.single_apply]

def cone (V : Type*) [Fintype V] : Set (Form V) := {q | ∀ x, 0 ≤ test x q}

omit [DecidableEq V] in
theorem cone_convex : Convex ℝ (cone V) := by
  intro q hq r hr a b ha hb _ x
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hq x)) (mul_nonneg hb (hr x))

omit [DecidableEq V] in
theorem cone_interior : (interior (cone V)).Nonempty := by
  let C := {q : Form V | ∀ i, 0 < q i}
  have hopen : IsOpen C := by
    rw [show C = ⋂ i, {q : Form V | 0 < q i} by ext; simp [C]]
    exact isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (continuous_apply _)
  have hsub : C ⊆ cone V := fun q hq x =>
    Finset.sum_nonneg fun i _ => mul_nonneg (hq i).le (sq_nonneg _)
  exact ⟨fun _ => 1, interior_maximal hsub hopen (fun _ => zero_lt_one)⟩

/-- Matrices read by a nonnegative functional on the cone of forms. -/
def distance (L : Form V →ₗ[ℝ] ℝ) : Matrix V V ℝ := Matrix.of fun i j => L (pair i j)

variable (L : Form V →ₗ[ℝ] ℝ) (hn : ∀ q ∈ cone V, 0 ≤ L q)


theorem eq_zero_of_dist (hz : ∀ i j, distance L i j = 0) : L = 0 := by
  ext ij
  exact hz ij.1 ij.2

include hn in
theorem semi_of_triangle (ht : ∀ t, 0 ≤ L (triangle t)) : Semi (distance L) where
  nn i j := hn _ (fun x => by rw [test_pair]; positivity)
  symm i j := by
    change L (pair i j) = L (pair j i)
    apply le_antisymm
    · apply sub_nonneg.mp
      rw [← map_sub]
      exact hn _ fun x => by rw [map_sub, test_pair, test_pair]; nlinarith
    · apply sub_nonneg.mp
      rw [← map_sub]
      exact hn _ fun x => by rw [map_sub, test_pair, test_pair]; nlinarith
  diag i := by
    change L (pair i i) = 0
    have hn' := hn (-pair i i) (fun x => by simp)
    rw [map_neg] at hn'
    exact le_antisymm (neg_nonneg.mp hn') (hn _ (fun x => by simp))
  tri i j k := by
    have h := ht (i,j,k)
    simp only [triangle, map_sub, map_add] at h
    exact sub_nonneg.mp h

/-- Grounding at o gives the usual Gram matrix. -/
private def gram (o : V) : Matrix V V ℝ :=
  Matrix.of fun i j => (distance L i o + distance L j o - distance L i j) / 2

include hn in
private theorem gram_psd (o : V) (hm : Semi (distance L)) : (gram L o).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    simp only [Matrix.conjTranspose_apply, gram, Matrix.of_apply, star_trivial]
    rw [hm.symm j i]
    ring
  intro y
  let q : Form V := ∑ i, ∑ j, (y i * y j / 2) • (pair i o + pair j o - pair i j)
  have hq : q ∈ cone V := by
    intro x
    have he : test x q = (∑ i, y i * (x i - x o)) ^ 2 := by
      simp only [q, map_sum, map_smul, smul_eq_mul, map_sub, map_add, test_pair]
      rw [sq (∑ i, _), Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [he]
    positivity
  convert hn q hq using 1
  simp only [q, dotProduct, Matrix.mulVec, gram, distance, Matrix.of_apply, Pi.star_apply,
    star_trivial, Finset.mul_sum, map_sum, map_smul, map_sub, map_add, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

include hn in
theorem euclidean (o : V) (hm : Semi (distance L)) :
    ∃ v : V → EuclideanSpace ℝ V, ∀ i j, distance L i j = ‖v i - v j‖ ^ 2 := by
  obtain ⟨R, hr⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (gram_psd L hn o hm).nonneg
  rw [Matrix.star_eq_conjTranspose] at hr
  let v : V → EuclideanSpace ℝ V := fun i => WithLp.toLp 2 (fun k => R k i)
  have he (i j : V) : ∑ k, R k i * R k j = gram L o i j := by
    rw [hr]
    simp [Matrix.mul_apply]
  refine ⟨v, fun i j => ?_⟩
  rw [EuclideanSpace.norm_sq_eq]
  simp only [v, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  have hs : (∑ k, (R k i - R k j)^2) =
      (∑ k, R k i * R k i) + (∑ k, R k j * R k j) - 2 * (∑ k, R k i * R k j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hs, he, he, he]
  simp only [gram, Matrix.of_apply, hm.diag]
  ring

end ThinTrees.Midpoint.SDP
