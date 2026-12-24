module

public import ThinTrees.ExecTemplateLocal

@[expose] public section

/-! # PSD directions in the generated order -/

namespace ThinTrees.ExecTemplate
open ThinTrees.Runtime Runtime.Halving RuntimeThreshold Marginal
open Midpoint Midpoint.Program RuntimeEntropy.ChartOrder
open RuntimeEllipsoid (vector)

open Matrix
open Optimization.Symmetric (eliminate)

theorem range_order {V : Type} [Fintype V] (a : Index V) :
    List.range (Fintype.card V) = (List.ofFn a.symm).map fun i => (a i).val := by
  simp only [List.map_ofFn,Function.comp_def,Equiv.apply_symm_apply]
  simpa using Runtime.tabulate_eq (Fintype.card V) id

variable {m : ℕ} {O : Label m} {G D : Type} [Fintype G] [Fintype D]
    {R : Program (Vid O) ↥O G D} {x : Form} {e : Index ↥O} {g : Index G} {d : Index D}


namespace Data
variable (h : Data R x e g d)
include h

lemma matrix_eq (y : Chart.K ↥O G D → ℚ) (l : D) :
    RuntimeEntropy.matrix 1 (vector (chart e g d).symm y)
      (RuntimeEntropy.layout (count x) (grids x) (d l).val) =
      RuntimeEllipsoid.matrix (vertex e).symm (Threshold.Entropy.kernel y l) := by
  have he : count x * 2 = Fintype.card (Vid O) := h.vertices
  have ha (i j : Vid O) :
      RuntimeEntropy.address (count x) (grids x) (d l).val (vertex e i).val (vertex e j).val =
        (((chart e g d).symm.symm (Chart.Kidx l i j)).val,
         ((chart e g d).symm.symm (Chart.Kidx l j i)).val) :=
    Prod.ext (h.ker_eq l i j) (h.ker_eq l j i)
  rw [RuntimeEntropy.layout,he,range_order (vertex e)]
  simp only [RuntimeEntropy.matrix,List.map_ofFn,Function.comp_def,
    ha,RuntimeEntropy.entry_eq,RuntimeEllipsoid.matrix,Threshold.Entropy.kernel,Chart.project]
  rfl

lemma quadratic_eq (M : DenseLP.Machine) (l : D) (y z : Chart.K ↥O G D → ℚ) :
    quadratic M (RuntimeEntropy.layout (count x) (grids x) (d l).val)
        (vector (chart e g d).symm y) (vector (chart e g d).symm z) =
      witness e y l ⬝ᵥ (Threshold.Entropy.kernel z l) *ᵥ witness e y l := by
  let a := vertex e
  have hh : (Threshold.Entropy.kernel y l).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (by ext i k; exact Chart.project_symm _ _ _ _ _)
  have ht := RuntimePSD.run_eq M ((List.ofFn a.symm).map a) (hh.submatrix a.symm)
  rw [RuntimePSD.permute a,List.map_map] at ht
  simp only [Function.comp_def] at ht
  have he : direction M (RuntimeEllipsoid.matrix a.symm (Threshold.Entropy.kernel y l)) =
      vector a.symm (witness e y l) := by
    unfold direction RuntimePSD.check
    rw [show (RuntimeEllipsoid.matrix a.symm (Threshold.Entropy.kernel y l)).length =
      Fintype.card (Vid O) from List.length_ofFn,range_order a]
    change (RuntimePSD.run M (RuntimeDet.pack ((Threshold.Entropy.kernel y l).submatrix a.symm a.symm),_)).headD _ = _
    rw [ht]
    change _ = vector a.symm ((eliminate (List.ofFn a.symm) (Threshold.Entropy.kernel y l)).getD 0)
    cases eliminate (List.ofFn a.symm) (Threshold.Entropy.kernel y l) <;>
      simp only [RuntimePSD.output,Option.map_none,Option.toList_none,List.map_nil,List.headD_nil,
        Option.getD_none,vector,Pi.zero_apply,List.ofFn_const,Option.map_some,
        Option.toList_some,List.map_cons,List.headD_cons,Option.getD_some]
  rw [quadratic,h.matrix_eq,h.matrix_eq,he]
  dsimp only
  rw [RuntimeEllipsoid.mul_vector,RuntimeEllipsoid.dot_vector]

end Data
end ThinTrees.ExecTemplate
