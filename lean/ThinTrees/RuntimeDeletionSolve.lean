module

public import ThinTrees.RuntimeDeletionData
public import ThinTrees.RuntimeBasic

@[expose] public section

/-! # Checks on a trial optimum

An infeasible LP gives no promise on the optimizer's output. Verify its
length and every inequality in rational arithmetic before use. Conversely,
for a feasible LP the optimizer has to return a basic optimum and hence
pass the checks.
-/

namespace ThinTrees.Runtime.Deletion
open Site Site.Demand DenseLP DenseLP.Binary
open Turing.MultiTapeTM ComputableInPolyTime
open RuntimeEllipsoid (dot dot_time)
open LeafLP (Order)

def accepts (z : Instance) (v : List ℚ) : Bool :=
  decide (v.length = z.2.2.length) &&
    (z.1.zip z.2.1).all (fun p => decide (dot p.1 v ≤ p.2))

theorem accepts_time {X : Type} {enc : X ↪ List Bool} {z : X → Instance} {v : X → List ℚ}
    (hz : ComputableInPolyTime z enc encInstance) (hv : ComputableInPolyTime v enc encVec) :
    ComputableInPolyTime (fun a => accepts (z a) (v a)) enc encBool := by
  have hp := snd encVec (encProd encVec encRat)
  have h := rat_le' (dot_time hp.fst' (fst encVec (encProd encVec encRat))) hp.snd'
  exact bool_and' (hv.length_list'.decide_eq' hz.snd'.snd'.length_list')
    (allWith h hv ((zip encVec encRat).comp (hz.fst'.prod hz.snd'.fst')))

variable {V R : Type} [Fintype V] [Fintype R]
  (T : Table V R) (is : Order ((V ⊕ R) × Bool)) (js : Order V)

noncomputable def ordered := table is.elems js.elems T.matrix T.bounds T.prices

omit [Fintype R] in
theorem accepts_spec (v : V → ℚ) :
    accepts (ordered T is js) (js.elems.map v) = true ↔ T.Fits (DenseLP.cast v) := by
  classical
  have h : js.elems.toFinset = Finset.univ := by ext; simp [js.all]
  rw [← T.accepts]
  simp only [ordered,table,accepts,List.length_map,decide_true,Bool.true_and,
    List.zip_map',List.all_map,List.all_eq_true,Function.comp_def,decide_eq_true_eq,
    dot,List.map_map,← List.sum_toFinset _ js.nodup,h]
  exact ⟨fun h i => h i (is.all i),fun h i _ => h i⟩

omit [Fintype R] in
theorem value_spec (v : V → ℚ) :
    dot (ordered T is js).2.2 (js.elems.map v) = T.value v := by
  classical
  have h : js.elems.toFinset = Finset.univ := by ext; simp [js.all]
  simp only [ordered,table,dot,List.zip_map',List.map_map,Function.comp_def,
    ← List.sum_toFinset _ js.nodup,h]
  rfl

omit [Fintype R] in
theorem fits_of_accepts (v : List ℚ) (hv : accepts (ordered T is js) v = true) :
    ∃ u, T.Fits (DenseLP.cast u) := by
  classical
  have hv' := hv
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at hv'
  have hl := hv'.1
  simp only [ordered,table,List.length_map] at hl
  let u := fun j => v.getD (js.elems.idxOf j) 0
  have he : js.elems.map u = v := by
    apply List.ext_getElem (by simpa using hl.symm)
    intro i hi hi'
    simp only [List.getElem_map,u,js.nodup.idxOf_getElem,List.getD_eq_getElem _ _ hi']
  exact ⟨u,(accepts_spec T is js u).mp (he.symm ▸ hv)⟩

def Optimum (v : V → ℚ) : Prop :=
  T.Fits (DenseLP.cast v) ∧ T.Basic v ∧ ∀ y, T.Fits y → (T.value v:ℝ) ≤ T.objective y

theorem basic_result (B : Machine) (hf : ∃ y, T.Fits y) :
    ∃ v, basic B (ordered T is js) = js.elems.map v ∧ Optimum T v := by
  classical
  obtain ⟨y,hy⟩ := hf
  obtain ⟨v,he,hv,hm,hk⟩ := basic_spec B is.elems js.elems T.matrix T.bounds T.prices
    is.nodup is.all js.nodup js.all ⟨y,(T.feasible_iff _).mpr hy⟩
    (fun x hx => ((T.feasible_iff _).mp hx).1) (fun j => by unfold Table.prices; positivity)
  obtain ⟨sel,_,hd,ht⟩ := DenseLP.Solver.tight_basis T.matrix T.bounds v hk
  refine ⟨v,he,(T.feasible_iff _).mp hv,T.read_basis v sel hd ht,?_⟩
  intro x hx
  rw [T.cast,← T.prices_eq,← T.prices_eq]
  exact hm x ((T.feasible_iff _).mpr hx)

end ThinTrees.Runtime.Deletion
