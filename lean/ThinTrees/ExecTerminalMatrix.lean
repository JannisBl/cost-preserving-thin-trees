module

public import ThinTrees.ExecTerminalGround

@[expose] public section

/-! # Exact entries for each grounded affine matrix -/

namespace ThinTrees.ExecTerminal
open Marginal Midpoint Midpoint.SDP Midpoint.SDP.Ellipsoid
open RuntimeRetained (V Coord)
open Runtime.PrizePath (edge)
open ThinTrees.Runtime (maskOf)
open SmoothedSDP.Ellipsoid

variable {m : ℕ} {O : Label m} {G D : Type} {f : Data}
  {P : Program (V O) ↥O G D} {ord : Active.Order O}
  (ho : O.Nonempty) (hs : P.RootSetup ord) (hf : Represents P f)

include ho hs hf in
lemma atMatrix_eq (s : Label m) (p : V O × V O)
    {b : Sample} {x : Coord O → ℚ} (h : Reads b x) :
    atMatrix (f,maskOf s) (edge p) b = matrixQ P (signs O s) (last ord ho) x p.1 p.2 := by
  let g := last ord ho
  apply Rat.cast_injective (α := ℝ)
  have hm := matrix_cast P (signs O s) g _ _ hf.coeff hf.eps x
  have he : (matrixQ P (signs O s) g x p.1 p.2 : ℝ) =
      evaluate g p (slack P (signs O s) (decode (signs O s) (embed x))) :=
    congrArg (fun A => A p.1 p.2) hm
  have hc (i : ↥O) : chord i.val.val = edge (P.left i,P.right i) := by rw [hf.left,hf.right]; rfl
  rw [he,← answer_real]
  simp only [atMatrix,hf.mask,endPoint_eq ho hs hf,ids_eq,triangles_eq,List.map_map,
    Function.comp_def,order_sum,sum_path hf,fromDel_eq s h,fromTri_eq s h,one_eq,hc]
  simp only [Rat.cast_sub,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,
    Rat.cast_sum,hf.eps,hf.coeff,pair_eq,tri_eq,slack,primalSlack,map_sub,map_add,map_smul,
    map_sum,smul_eq_mul,selected,RationalVariables.real,apply_ite (fun i : ℚ => (i : ℝ)),
    Rat.cast_zero,g]

end ThinTrees.ExecTerminal
