module

public import ThinTrees.RuntimeMarginalInput
public import ThinTrees.RuntimeBasic
public import ThinTrees.DenseMarginal
public import ThinTrees.MarginalAlgorithm

@[expose] public section

/-! # Returning sparse exact rational weights

The LP variables follow the first argument's column order. Pair the
answers with those columns and delete exactly the zero variables. If
the target itself occurs, its singleton output bypasses the LP.
-/

namespace ThinTrees.RuntimeMarginal
open Marginal DenseLP DenseLP.Binary DenseLP.MarginalRows
open RuntimeEllipsoid (label stopped stopped_spec columns_spec)
open Turing.MultiTapeTM ComputableInPolyTime

abbrev Output := List (List Bool × ℚ)
abbrev encOutput := encList (encProd encBits encRat)

/-- Every tree is listed once, with its exact positive weight. -/
def Represents {m : ℕ} (z : Result m) (out : Output) : Prop :=
  ∃ L : List (Label m), L.Nodup ∧ L.toFinset = z.support ∧
    out = L.map (fun T => (label T,z.weight T))

def extract (cols : Columns) (weights : List ℚ) : Output :=
  (cols.zip weights).filter fun q => decide (q.2 ≠ 0)

def finish (P : Machine) (x : List ℚ) (A : Columns) : Output :=
  let cols := RuntimeEllipsoid.columns x A
  if stopped x A then cols.map (fun T => (T,1))
  else extract cols (basic P (program x cols))

section Time

variable {X : Type} {enc : X ↪ List Bool} {cols : X → Columns} {weights : X → List ℚ}

theorem extract_time (hc : ComputableInPolyTime cols enc encColumns)
    (hw : ComputableInPolyTime weights enc encVec) :
    ComputableInPolyTime (fun i => extract (cols i) (weights i)) enc encOutput :=
  (ComputableInPolyTime.filter (decide_ne (snd encBits encRat) (const 0))).comp
    ((zip encBits encRat).comp (hc.prod hw))

theorem finish_time (P : Machine)
    {x : X → List ℚ} {A : X → Columns}
    (hx : ComputableInPolyTime x enc encVec) (hA : ComputableInPolyTime A enc encColumns) :
    ComputableInPolyTime (fun i => finish P (x i) (A i)) enc encOutput := by
  have hc := RuntimeEllipsoid.columns_time hx hA
  have hp : ComputableInPolyTime (fun t : List Bool => (t, (1:ℚ))) encBits (encProd encBits encRat) :=
    id'.prod (const 1)
  exact (RuntimeEllipsoid.stopped_time hx hA).ite (hp.map.comp hc)
    (extract_time hc ((basic_time P).comp (program_time hx hc)))

end Time

section Correctness
variable {m : ℕ} {F : Finset (Label m)} {x : QVector m}

private theorem pair_same {α β γ : Type} (xs : List α) (f : α → β) (g : α → γ) :
    (xs.map f).zip (xs.map g) = xs.map fun i => (f i,g i) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons, List.zip_cons_cons, ih]

theorem extract_spec {js : List ↥F} (hj : js.Nodup) (he : ∀ j, j ∈ js) (z : ↥F → ℚ) :
    Represents (output F z) (extract (js.map fun j => label j.val) (js.map z)) := by
  let keep := fun j : ↥F => decide (z j ≠ 0)
  refine ⟨(js.filter keep).map Subtype.val, (hj.filter _).map Subtype.val_injective, ?_, ?_⟩
  · ext T
    simp only [List.mem_toFinset,List.mem_map,List.mem_filter,keep,decide_eq_true_eq,
      he,true_and,output,Finset.mem_filter]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨j.property,by rwa [padded_val]⟩
    rintro ⟨hT,hz⟩
    exact ⟨⟨T,hT⟩,fun he => hz ((padded_val F z ⟨T,hT⟩).trans he),rfl⟩
  · simp only [extract,pair_same,List.filter_map,Function.comp_def,List.map_map,
      output,padded_val,keep]

/-- Specialization of the active-row uniqueness property to the explicitly
ordered marginal program. -/
theorem solves (P : Machine) (x : QVector m) (js : List ↥F)
    (hj : js.Nodup) (hj' : ∀ j, j ∈ js) (hf : ∃ z, Basic x F z) :
    ∃ z : ↥F → ℚ,
      basic P (table (rowOrder js) js (matrix F) (rhs F x) 0) = js.map z ∧
      Basic x F (output F z) := by
  obtain ⟨w,hw⟩ := hf
  obtain ⟨z,hz,hfeas,_,hkeep⟩ := basic_spec P (rowOrder js) js (matrix F) (rhs F x) 0
    (rowOrder_nodup hj) (rowOrder_mem hj') hj hj' (feasible_of_basic hw)
    (fun v hv => ((feasible F x v).mp hv).2) (fun _ => le_rfl)
  exact ⟨z,hz,MarginalRows.correct hfeas hkeep⟩

theorem basic_output (P : Machine)
    {L : List (Label m)} (hl : L.Nodup) (he : L.toFinset = F) (hf : ∃ z, Basic x F z) :
    ∃ z : Result m, Basic x F z ∧ Represents z
      (extract (L.map label) (basic P (program (List.ofFn x) (L.map label)))) := by
  obtain ⟨js,hj,hj',hm⟩ := ordered hl he
  obtain ⟨z,hz,hb⟩ := solves P x js hj hj' hf
  have he' : L.map label = js.map fun j => label j.val := by
    rw [← hm,List.map_map]; rfl
  rw [he',program_spec,hz]
  exact ⟨_,hb,extract_spec hj hj' z⟩

theorem finish_spec (P : Machine)
    {A : List (Label m)} {D : Ellipsoid} {r : QVector m → Label m}
    (h : Run D x r (limit D x) A) :
    ∃ z : Result m, Basic x (columns x A) z ∧ Represents z
      (finish P (List.ofFn x) (A.map label)) := by
  obtain ⟨L,hl,he,hc⟩ := columns_spec x A
  simp only [finish,stopped_spec,hc]
  split
  · rename_i hstop
    have hb := finish_basic P.solver.marginal h
    rw [Marginal.finish,ite_eq_left hstop] at hb
    refine ⟨_,hb,L,hl,he,?_⟩
    rw [List.map_map]; rfl
  exact basic_output P hl he (basic_exists h.hull)

end Correctness
end ThinTrees.RuntimeMarginal
