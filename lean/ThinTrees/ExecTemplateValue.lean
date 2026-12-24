module

public import ThinTrees.ExecTemplatePSD

@[expose] public section

/-! # Correctness of the generated row values -/

namespace ThinTrees.ExecTemplate
open ThinTrees.Runtime Runtime.Halving RuntimeThreshold Marginal
open Midpoint Midpoint.Program RuntimeEntropy.ChartOrder
open RuntimeEllipsoid (vector)

lemma val_flat {A : Type} (f : A → Expr) (l : List A) (b : ℚ) (x y : List ℚ) :
    val b x y (l.flatMap f) = (l.map fun i => val b x y (f i)).sum := by
  induction l with
  | nil => simp [val]
  | cons i l ih => rw [List.flatMap_cons,val_append,ih,List.map_cons,List.sum_cons]

variable {m : ℕ} {O : Label m} {G D : Type} [Fintype G] [Fintype D]
    {R : Program (Vid O) ↥O G D} {x : Form} {e : Index ↥O} {g : Index G} {d : Index D}


namespace Data
variable (h : Data R x e g d)
include h

lemma val_edges (f : ℕ → Expr) (b : ℚ) (a c : List ℚ) :
    val b a c ((List.range (count x)).flatMap f) =
      ∑ i, val b a c (f (e i).val) := by
  rw [val_flat,h.size,range_order e,List.map_map,List.map_ofFn,List.sum_ofFn]
  exact e.symm.sum_comp (fun i => val b a c (f (e i).val))

lemma val_path (b : ℚ) (a c : List ℚ) :
    val b a c ((path x).flatMap fun ij => N x (endpoint x ij.1) (endpoint x ij.2)) =
      ∑ ij ∈ R.path, val b a c (proj (chart e g d).symm Chart.Nidx 0 ij.1 ij.2) := by
  have ht : (path x).toFinset = R.path.image PrizePath.edge := by
    ext ij
    rw [List.mem_toFinset,Finset.mem_image,h.hp]
  rw [val_flat,← List.sum_toFinset _ h.hs,ht,Finset.sum_image PrizePath.edge_injective.injOn]
  simp only [PrizePath.edge,h.endpoint_eq,h.N_eq]

variable (U S : Label m) (M : DenseLP.Machine) (b : ℚ) (a c : Chart.K ↥O G D → ℚ)

lemma val_target :
    valueAt M b (vector (chart e g d).symm a)
      (realize (maskOf U) (maskOf S) (makeTarget x)) (vector (chart e g d).symm c) =
      eval e R (signs O S) (free O U) b a .target c := by
  simp only [makeTarget,fixed,targetExpr,realize,List.flatMap_nil,List.append_nil,
    valueAt,Bool.false_eq_true,ite_false,val_minus,val_times,val_lit,h.val_path,
    h.val_edges,h.s_eq,h.gap_eq,val_proj,val_wire,val_variableAt,arg,ite_true,
    eval,Threshold.ratValue,Threshold.ratPoint,h.he,h.hc]

lemma bessel_piece (j : G) (i : ↥O) :
    besselPiece x (g j).val (e i).val = fill (chart e g d).symm j i := by
  simp only [besselPiece,sq,h.label_eq,h.rv_eq,fill]

lemma val_bessel (j : G) :
    valueAt M b (vector (chart e g d).symm a)
      (realize (maskOf U) (maskOf S) (makeBessel x (g j).val)) (vector (chart e g d).symm c) =
      eval e R (signs O S) (free O U) b a (.bessel j) c := by
  have hh := h.val_edges (select (maskOf U) (maskOf S) ∘ besselPiece x (g j).val)
    b (vector (chart e g d).symm a) (vector (chart e g d).symm c)
  simp only [Function.comp_def,h.bessel_piece,fill_eq _ R U S,← Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.univ_inter,← Finset.mul_sum] at hh
  simp only [makeBessel,besselExpr,A,sq,realize,List.flatMap_map,valueAt,
    Bool.false_eq_true,ite_false,val_append,hh,val_minus,val_times,val_lit,h.u_eq,h.v_eq,
    val_wire,ite_true,h.he,eval,Threshold.ratValue,Threshold.ratPoint]
  have he : val b (vector (chart e g d).symm a) (vector (chart e g d).symm c) [] = 0 := rfl
  rw [he]
  ring

lemma value_eq (r : Threshold.Row ↥O G D) :
    valueAt M b (vector (chart e g d).symm a)
      (realize (maskOf U) (maskOf S) (inst x e g d r)) (vector (chart e g d).symm c) =
      eval e R (signs O S) (free O U) b a r c := by
  by_cases hp : ∃ l, r = .psd l
  · obtain ⟨l,rfl⟩ := hp
    exact h.quadratic_eq M l a c
  by_cases hb : ∃ j, r = .bessel j
  · obtain ⟨j,rfl⟩ := hb
    exact h.val_bessel U S M b a c j
  by_cases ht : r = .target
  · subst r
    exact h.val_target U S M b a c
  rw [h.local_eq r (not_exists.mp hp) (not_exists.mp hb) ht,realize_eq]
  cases r <;> try rfl
  exact (hp ⟨_,rfl⟩).elim

end Data
end ThinTrees.ExecTemplate
