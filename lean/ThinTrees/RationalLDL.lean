module

public import ThinTrees.Frame

@[expose] public section

/-! # Rational coordinates for LDLᵀ elimination

The ith row of the inverse lower factor is a unit vector minus the
solution of the preceding principal system, extended by zero. This
expresses the triangular coordinates using rational minors.
-/

noncomputable section
namespace ThinTrees.Frame.Elimination
open Matrix Finset

variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
def castM : Matrix (Fin n) (Fin n) ℝ := A.map (fun x => (x:ℝ))

theorem pos (h : (castM A).PosDef) : A.PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    have hh := h.isHermitian.apply i j
    simp [castM,Matrix.map_apply] at hh
    simpa using hh
  intro v hv
  let w : Fin n → ℝ := fun i => v i
  have hw : w ≠ 0 := by
    intro he
    apply hv
    ext i
    simpa [w] using congrFun he i
  have hp := h.dotProduct_mulVec_pos hw
  rw [star_trivial] at hp ⊢
  have he : ((v ⬝ᵥ A *ᵥ v:ℚ) : ℝ) = w ⬝ᵥ castM A *ᵥ w := by
    simp [castM,w,mulVec,dotProduct,Matrix.map_apply]
  exact_mod_cast (he.symm ▸ hp : 0 < ((v ⬝ᵥ A *ᵥ v:ℚ) : ℝ))

def minor (i : Fin n) : Matrix ↥(Iio i) ↥(Iio i) ℚ :=
  A.submatrix Subtype.val Subtype.val

def sol (i : Fin n) := (minor A i)⁻¹ *ᵥ (fun j : ↥(Iio i) => A j i)

def pad (i j : Fin n) := if h : j ∈ Iio i then sol A i ⟨j,h⟩ else 0
def row (i : Fin n) := Pi.single i (1:ℚ) - pad A i
def factor : Matrix (Fin n) (Fin n) ℚ := Matrix.of (row A)
def pivot (i : Fin n) := row A i ⬝ᵥ A *ᵥ row A i

theorem upper {i j : Fin n} (hij : i < j) : row A i j = 0 := by
  simp [row,pad,hij.ne',not_lt.mpr hij.le]

theorem pivot_pos (h : A.PosDef) (i : Fin n) : 0 < pivot A i := by
  have hn : row A i ≠ 0 := by
    intro he
    have hh := congrFun he i
    simp [row,pad] at hh
  simpa [pivot] using h.dotProduct_mulVec_pos hn

theorem cancel (h : A.PosDef) {i j : Fin n} (hj : j < i) : (A *ᵥ row A i) j = 0 := by
  have hp : (minor A i).PosDef := h.submatrix Subtype.val_injective
  have hsol : minor A i *ᵥ sol A i = (fun k : ↥(Iio i) => A k i) := by
    rw [sol,mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hp.det_pos.ne'),one_mulVec]
  have hpad : (A *ᵥ pad A i) j = A j i := by
    have he := congrFun hsol (⟨j,mem_Iio.mpr hj⟩ : ↥(Iio i))
    calc
      _ = ∑ k ∈ Iio i, A j k * pad A i k := by
        symm
        apply sum_subset (subset_univ _)
        intro k _ hk
        simp [pad,hk]
      _ = ∑ k : ↥(Iio i), A j k * pad A i k := sum_subtype _ (fun _ => Iff.rfl) _
      _ = _ := by
        simp only [pad,dite_eq_left (Subtype.property _)]
        exact he
  rw [row,mulVec_sub,Pi.sub_apply,hpad]
  simp [mulVec_single]

theorem orthogonal (h : A.PosDef) {i j : Fin n} (hne : i ≠ j) :
    row A i ⬝ᵥ A *ᵥ row A j = 0 := by
  have hz {u v : Fin n} (hu : u < v) : row A u ⬝ᵥ A *ᵥ row A v = 0 := by
    apply sum_eq_zero
    intro k _
    rcases lt_or_ge k v with hk|hk
    · exact mul_eq_zero_of_right _ (cancel A h hk)
    exact mul_eq_zero_of_left (upper A (hu.trans_le hk)) _
  rcases lt_or_gt_of_ne hne with hij|hij
  · exact hz hij
  have hh := h.isHermitian.star_dotProduct_mulVec_comm (row A i) (row A j)
  simp only [star_trivial] at hh
  exact hh.trans (hz hij)

theorem factor_identity (h : A.PosDef) :
    factor A * A * (factor A)ᵀ = diagonal (pivot A) := by
  rw [Matrix.mul_assoc]
  ext i j
  change row A i ⬝ᵥ A *ᵥ row A j = diagonal (pivot A) i j
  by_cases he : i = j
  · subst j
    rw [diagonal_apply_eq]
    rfl
  rw [diagonal_apply_ne _ he]
  exact orthogonal A h he

theorem cast_identity (h : A.PosDef) :
    castM (factor A) * castM A * (castM (factor A))ᵀ =
      diagonal (fun i => (pivot A i : ℝ)) := by
  have he := congrArg (castM (n := n)) (factor_identity A h)
  have hm (D F : Matrix (Fin n) (Fin n) ℚ) : castM (D*F) = castM D * castM F := by
    ext; simp [Matrix.mul_apply,castM,Matrix.map_apply]
  rw [hm,hm] at he
  refine he.trans ?_
  ext i j
  by_cases hij : i = j <;> simp [castM,Matrix.map_apply,hij]

end ThinTrees.Frame.Elimination
