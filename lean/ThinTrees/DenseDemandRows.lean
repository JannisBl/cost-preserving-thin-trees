module

public import ThinTrees.DenseLP
public import ThinTrees.DemandTimeBasis

@[expose] public section
/-! Encode a sparse demand LP, retaining multiplicities. For each equality,
use both orientations. For a one-sided constraint, repeat its orientation.
The selected basis can therefore be read back by ignoring the signs. -/

noncomputable section
namespace ThinTrees.Site.Demand.Table
open Finset Matrix
open scoped Classical

variable {V R : Type} [Fintype V] (T : Table V R)

def sign : (V ⊕ R) × Bool → ℚ
  | (.inl _, _) => -1
  | (.inr r, rev) => if rev && (T.rows r).eq then -1 else 1

def matrix : Matrix ((V ⊕ R) × Bool) V ℚ :=
  Matrix.of fun i j => T.sign i * T.coefficient i.1 j

def bounds (i : (V ⊕ R) × Bool) : ℚ := T.sign i * T.rhs i.1
def prices (j : V) : ℚ := T.price j

private theorem count_sum (l : List V) (x : V → ℝ) :
    (∑ v, (l.count v:ℝ) * x v) = (l.map x).sum := by
  rw [sum_list_map_count]
  simp only [nsmul_eq_mul]
  symm
  apply sum_subset (subset_univ _)
  intro i _ hi
  simp [List.count_eq_zero_of_not_mem (fun h => hi (List.mem_toFinset.mpr h))]

private theorem unit_row (v : V) (rev : Bool) (x : V → ℝ) :
    (∑ j, (T.matrix (.inl v,rev) j:ℝ)*x j) ≤ (T.bounds (.inl v,rev):ℝ) ↔ 0 ≤ x v := by
  simp [matrix,sign,bounds,coefficient,rhs,ite_mul,mul_ite,apply_ite (fun z : ℚ => (z:ℝ))]

private theorem row (r : R) (rev : Bool) (x : V → ℝ) :
    (∑ j, (T.matrix (.inr r,rev) j:ℝ)*x j) ≤ (T.bounds (.inr r,rev):ℝ) ↔
    let left := ((T.rows r).left.map x).sum
    let right := ((T.rows r).right.map x).sum + if (T.rows r).one then 1 else 0
    if rev && (T.rows r).eq then right ≤ left else left ≤ right := by
  simp only [matrix,of_apply,bounds,coefficient,rhs,sign,Rat.cast_mul, mul_assoc,
    ← mul_sum,Rat.cast_sub,Rat.cast_natCast,sub_mul,sum_sub_distrib,count_sum]
  cases (rev && (T.rows r).eq) <;> cases (T.rows r).one <;>
    simp <;> constructor <;> intro h <;> linarith

theorem feasible_iff (x : V → ℝ) : DenseLP.Feasible T.matrix T.bounds x ↔ T.Fits x := by
  constructor
  · intro h
    refine ⟨fun v => (T.unit_row v false x).mp (h _),fun r => ?_⟩
    have hl := (T.row r false x).mp (h _)
    have hu := (T.row r true x).mp (h _)
    cases he : (T.rows r).eq <;> simp [he] at hl hu ⊢
    · exact hl
    · exact le_antisymm hl hu
  · rintro ⟨hn,hr⟩ (⟨v|r,rev⟩)
    · exact (T.unit_row v rev x).mpr (hn v)
    refine (T.row r rev x).mpr ?_
    have h := hr r
    cases rev <;> cases he : (T.rows r).eq <;> simp [he] at h ⊢ <;> first | exact h | exact h.le | exact h.ge

theorem prices_eq (x : V → ℝ) : DenseLP.obj T.prices x = T.objective x := by
  simp [DenseLP.obj,prices,objective]

theorem read_basis (x : V → ℚ) (sel : V → (V ⊕ R) × Bool)
    (hd : (T.matrix.submatrix sel id).det ≠ 0)
    (he : (T.matrix.submatrix sel id) *ᵥ x = fun i => T.bounds (sel i)) : T.Basic x := by
  let B : Matrix V V ℚ := Matrix.of fun i => T.coefficient (sel i).1
  let M := T.matrix.submatrix sel id
  have h (y : V → ℚ) (i : V) : (M *ᵥ y) i = T.sign (sel i) * (B *ᵥ y) i := by
    simp only [mulVec,dotProduct,M,B,submatrix_apply,matrix,of_apply,id_eq,mul_sum,mul_assoc]
  refine ⟨fun i => (sel i).1,?_,?_⟩
  · have hi : Function.Injective M.mulVec :=
      mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hd))
    have hj : Function.Injective B.mulVec := by
      intro u v huv
      apply hi
      ext i
      rw [h,h,huv]
    exact ((isUnit_iff_isUnit_det B).mp (mulVec_injective_iff_isUnit.mp hj)).ne_zero
  · funext i
    have hn : T.sign (sel i) ≠ 0 := by
      rcases hsel : sel i with ⟨v|r,k⟩
      · simp [sign]
      · simp only [sign]; split <;> norm_num
    apply mul_left_cancel₀ hn
    exact (h x i).symm.trans (congrFun he i)

end ThinTrees.Site.Demand.Table
