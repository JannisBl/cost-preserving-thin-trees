module

public import ThinTrees.ExecTerminalMatrix

@[expose] public section

/-! # Agreement of the machine and the terminal deletion rule -/

namespace ThinTrees.ExecTerminal
open Marginal Midpoint Midpoint.SDP Midpoint.SDP.Ellipsoid
open RuntimeRetained (V Coord)
open Runtime.PrizePath (edge)
open ThinTrees.Runtime (maskOf)
open RuntimeTerminal (coefficients)
open RuntimeEllipsoid (vector)
open Turing.MultiTapeTM

variable (M : DenseLP.Machine)
variable {m : ℕ} {O : Label m} {G D : Type} {f : Data}
  (P : Program (V O) ↥O G D) (ord : Active.Order O)
  (ho : O.Nonempty) (hs : P.RootSetup ord) (hf : Represents P f)

lemma pivot_eq (O : Label m) :
    (pivots O).elems.map (fun i => ((orderEquiv (pivots O)).symm i).val) =
      List.range (Fintype.card (V O)) := by
  rw [← order_list,List.map_ofFn]
  apply List.ext_getElem (by simp)
  intro i hi hi'
  simp

include hs hf

lemma assemble_eq (s : Label m) :
    assemble (f,maskOf s) =
      chart (orderEquiv (coords O)) (orderEquiv (pivots O)).symm P (signs O s) (last ord ho)
        (scalars O).elems (pivots O).elems := by
  have hm (i j : V O) :
      entry (slots (maskOf O)) (atMatrix (f,maskOf s) (vertex O i,vertex O j)) =
      coefficients (orderEquiv (coords O))
        (fun x => matrixQ P (signs O s) (last ord ho) x i j) := by
    exact entry_eq _ _ (fun _ _ => atMatrix_eq ho hs hf s (i,j))
  have hr (i : RuntimeTerminal.Scalar (V O) ↥O) :
      entry (slots (maskOf O)) (atRow (maskOf s) (row O i)) =
      coefficients (orderEquiv (coords O)) (RuntimeTerminal.scalar (signs O s) i) :=
    entry_eq _ _ (fun _ _ => atRow_eq s i)
  simp only [assemble,hf.mask,rows_eq,vertices_eq,List.map_map,Function.comp_def,hr,hm,
    List.length_map,order_size,chart,pivot_eq,RuntimeTerminal.block,Equiv.symm_symm]
  rw [← order_list (pivots O)]
  simp only [List.map_ofFn,Function.comp_def]

lemma instance_eq (s : Label m) :
    instanceOf (f,maskOf s) =
      input (orderEquiv (coords O)) (orderEquiv (pivots O)).symm P (signs O s) (last ord ho)
        (scalars O).elems (pivots O).elems f.2.2.2.2.2 (f.2.2.2.2.1^2 / 4) := by
  simp only [instanceOf,assemble_eq P ord ho hs hf,hf.mask,slots_eq,List.map_map,Function.comp_def,
    price_eq s hf,initial_eq s hf,support_eq,input,vector]
  rw [← order_list (coords O)]
  simp only [List.map_ofFn,Function.comp_def]


theorem retain_eq (s : Label m) :
    retain M f (maskOf s) =
    maskOf (MoveSearch.retained (solver P ord ho) f.2.2.2.2.1 s) := by
  have hc : rational P.C = f.2.2.2.2.2 :=
    Rat.cast_injective (α := ℝ) ((rational_eq hf.coeff).trans hf.coeff.symm)
  rw [retain,hf.mask,addresses_eq,instance_eq P ord ho hs hf,
    compute_eq M _ _ P _ _ _ _ hf.coeff hf.eps (order_size (pivots O)),← hc]
  exact RuntimeRetained.finish_eq _ _ s _

end ThinTrees.ExecTerminal
