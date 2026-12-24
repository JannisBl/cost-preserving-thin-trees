module

public import ThinTrees.RuntimeEntropyPoly
public import ThinTrees.RuntimePSDOrder

@[expose] public section

/-! # The PSD row in the explicit threshold scan

Store the coordinate pairs in pivot order. The witness is computed from
the center, and the quadratic form reads the other vector. -/

namespace ThinTrees.RuntimeThreshold
open RuntimeEntropy RuntimeDet
open DenseLP.Binary (encVec)
open RuntimeEllipsoid (vector dot mul dot_time mul_time)
open Midpoint Midpoint.Program Threshold Matrix
open Turing.MultiTapeTM ComputableInPolyTime

variable (P : DenseLP.Machine)

def direction (A : Mat) : List ℚ :=
  (RuntimePSD.check P A).headD (List.replicate A.length 0)

def quadratic (f : Fields) (x y : List ℚ) :=
  let w := direction P (matrix 1 x f)
  dot w (mul (matrix 1 y f) w)

theorem direction_time : ComputableInPolyTime (direction P) encMat encVec :=
  listHeadDWithInput (Runtime.runs_iff.mp (RuntimePSD.check_time P))
    (replicate (length_list encVec) (const 0))

theorem quadratic_time {X : Type} {enc : X ↪ List Bool} {x y : X → List ℚ} {f : X → Fields}
    (hf : ComputableInPolyTime f enc encFields)
    (hx : ComputableInPolyTime x enc encVec) (hy : ComputableInPolyTime y enc encVec) :
    ComputableInPolyTime (fun i => quadratic P (f i) (x i) (y i)) enc encRat := by
  have hw := (direction_time P).comp (matrix_time 1 hx hf)
  exact dot_time hw (mul_time (matrix_time 1 hy hf) hw)

section Correctness
variable {E G D : Type} [Fintype E] [DecidableEq E] [Fintype G] [Fintype D]
    (e : Fin (Fintype.card (Chart.K E G D)) ≃ Chart.K E G D)

noncomputable def pivots (j : D) : Fields :=
  let a := (ChartOrder.ordinal (E × Bool)).symm
  (List.ofFn fun i => List.ofFn fun k =>
    ((e.symm (Chart.Kidx j (a i) (a k))).val,(e.symm (Chart.Kidx j (a k) (a i))).val),[])

theorem pivots_eq (x : Chart.K E G D → ℚ) (j : D) :
    matrix 1 (vector e x) (pivots e j) =
      RuntimeEllipsoid.matrix (ChartOrder.ordinal (E × Bool)).symm (Entropy.kernel x j) := by
  simp only [matrix,pivots,List.map_ofFn,Function.comp_def,entry_eq,RuntimeEllipsoid.matrix,
    Entropy.kernel,Chart.project]
  rfl

theorem quadratic_eq (j : D) (x y : Chart.K E G D → ℚ) :
    quadratic P (pivots e j) (vector e x) (vector e y) =
      witness x j ⬝ᵥ (Entropy.kernel y j) *ᵥ witness x j := by
  let a := ChartOrder.ordinal (E × Bool)
  have hh : (Entropy.kernel x j).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (by ext i k; exact Chart.project_symm _ _ _ _ _)
  have ht := RuntimePSD.test_eq P a _ hh
  rw [ChartOrder.ordinal_map] at ht
  have he : direction P (RuntimeEllipsoid.matrix a.symm (Entropy.kernel x j)) =
      vector a.symm (witness x j) := by
    unfold direction RuntimePSD.check
    rw [show (RuntimeEllipsoid.matrix a.symm (Entropy.kernel x j)).length =
      Fintype.card (E × Bool) from List.length_ofFn]
    change (RuntimePSD.run P (pack ((Entropy.kernel x j).submatrix a.symm a.symm),_)).headD _ = _
    rw [ht]
    change _ = vector a.symm ((RationalPSD.test (Entropy.kernel x j)).getD 0)
    cases RationalPSD.test (Entropy.kernel x j) <;>
      simp only [RuntimePSD.output,Option.map_none,Option.toList_none,List.map_nil,List.headD_nil,
        Option.getD_none,vector,Pi.zero_apply,List.ofFn_const,Option.map_some,
        Option.toList_some,List.map_cons,List.headD_cons,Option.getD_some,Function.comp_def]
  rw [quadratic,pivots_eq,pivots_eq,he]
  dsimp only
  rw [RuntimeEllipsoid.mul_vector,RuntimeEllipsoid.dot_vector]

end Correctness
end ThinTrees.RuntimeThreshold
