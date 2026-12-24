module

public import ThinTrees.RuntimeDeletionSets

@[expose] public section

/-! # Reading the failed test and computing the harmonic threshold -/

namespace ThinTrees.Runtime.Deletion.Round
open Site Site.Demand
open Turing.MultiTapeTM ComputableInPolyTime
open DenseLP.Binary (encVec)

abbrev Data := Input × List ℕ × List ℚ
abbrev encData := encProd encInput (encProd encIds encVec)

def read (y : Data) (j : Code) :=
  (((columns y.1.1 y.1.2.2.1.length).zip y.2.2).map fun p => if p.1 = j then p.2 else 0).sum

def terms (y : Data) :=
  y.1.2.2.2.2.map fun p => (switch y.1 y.2.1 p.1,switch y.1 y.2.1 p.2)

def centers (y : Data) :=
  (List.range y.1.1).filter fun i => (terms y).any fun p => decide (p.1 = i ∨ p.2 = i)

def distances (y : Data) :=
  (terms y).map fun p => read y (dist p.1 p.2)

def longer (l : List ℚ) (i : ℕ) :=
  (List.range l.length).filter fun j => decide (l.getD i 0 ≤ l.getD j 0)

def mark (l : List ℚ) (i : ℕ) : ℚ :=
  -((longer l i).length:ℚ) * l.getD i 0

def threshold (y : Data) :=
  let l := distances y
  first (List.range l.length) (mark l) 0

def scale (y : Data) := (distances y).getD (threshold y) 0 / 8

section Spec

variable {n m N t : ℕ} {P : Site n m}
  (M : Demand P N) (A : Tails P t) (D : Deleted P) (v : Site.Demand.Vector P)

noncomputable def data : Data := (input M A,deleted D,vector v)

theorem read_spec (j : Col (P.rank+1) P.ne) : read (data M A D v) (code j) = v j := by
  let js := cols (P.rank+1) P.ne
  have hu : js.elems.toFinset = Finset.univ := by ext; simp [js.all]
  change (((columns (P.rank+1) (input M A).2.2.1.length).zip (js.elems.map v)).map
    fun p => if p.1 = code j then p.2 else 0).sum = _
  rw [show (input M A).2.2.1.length = P.ne from List.length_ofFn,columns_spec]
  change (((js.elems.map code).zip (js.elems.map v)).map
    fun p => if p.1 = code j then p.2 else 0).sum = _
  simp only [List.zip_map',List.map_map,Function.comp_def,code_injective.eq_iff,
    ← List.sum_toFinset _ js.nodup,hu,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem read_dist (i j : Fin (P.rank+1)) :
    read (data M A D v) (dist i.val j.val) = v (.inl (i,j)) := read_spec M A D v (.inl (i,j))

theorem read_penalty (i : Fin (P.rank+1)) :
    read (data M A D v) (penalty i.val) = v (.inr (.inr i)) := read_spec M A D v (.inr (.inr i))

theorem terms_spec :
    terms (data M A D v) = List.ofFn fun i =>
      ((M.term A D i true).val,(M.term A D i false).val) := by
  change (List.ofFn fun i => ((M.record (i,true)).val,(M.record (i,false)).val)).map
    (fun p => (switch (input M A) (deleted D) p.1,switch (input M A) (deleted D) p.2)) = _
  simp only [List.map_ofFn,Function.comp_def,switch_spec,term]

theorem centers_spec : centers (data M A D v) = ids (M.centers A D) := by
  have hv : (data M A D v).1.1 = P.rank+1 := rfl
  unfold centers
  rw [hv,terms_spec,← ids_univ]
  have hm : (Finset.univ.filter fun i => i ∈ M.centers A D) = M.centers A D := by ext; simp
  refine (ids_filter _ _ _ ?_).trans (congrArg ids hm)
  intro i
  simp [List.any_eq_true,List.mem_ofFn,Fin.val_inj,Site.Demand.centers,Finset.mem_image]
  grind

theorem distances_spec : distances (data M A D v) = List.ofFn (Rounding.dist M A D v) := by
  simp only [distances,terms_spec,List.map_ofFn,Function.comp_def,read_dist]
  rfl

theorem longer_spec (i : Fin N) :
    longer (distances (data M A D v)) i.val = ids (Rounding.longer M A D v i) := by
  simp only [longer,distances_spec,List.length_ofFn]
  exact ids_range _ _ (fun j => by simp)

theorem mark_spec (i : Fin N) :
    mark (distances (data M A D v)) i.val =
      -((Rounding.longer M A D v i).card:ℚ) * Rounding.dist M A D v i := by
  rw [mark,longer_spec,ids_length,distances_spec,lookup]

theorem threshold_spec (hN : 0 < N) : threshold (data M A D v) =
    (Rounding.threshold M A D v hN).val := by
  have hl : (distances (data M A D v)).length = N := by rw [distances_spec,List.length_ofFn]
  unfold threshold
  simp only [hl,← ids_univ,Rounding.threshold]
  exact first_ids _ _ _ _ (mark_spec M A D v)

theorem scale_spec (hN : 0 < N) : scale (data M A D v) = Rounding.scale M A D v hN := by
  rw [scale,threshold_spec M A D v hN,distances_spec,lookup]; rfl

end Spec
end ThinTrees.Runtime.Deletion.Round
