module

public import ThinTrees.RuntimeDeletionFactor
public import ThinTrees.RuntimeDeletionProgram
public import ThinTrees.RuntimeDeletionSolve
public import ThinTrees.RuntimeDeletionTime

@[expose] public section

/-! # The exact test on a single deletion

The LP may be infeasible, or its optimum may meet the required bound.
Both cases pass the demand test. In the remaining case we return the
basic optimum witnessing a strict violation, in the column order for
the distance, link, and site coordinates.
-/

namespace ThinTrees.Runtime.Deletion
open Site Site.Demand DenseLP.Binary
open DenseLP (Machine)
open Turing.MultiTapeTM ComputableInPolyTime
open RuntimeEllipsoid (dot dot_time)

abbrev Output := List (List ℕ × List ℚ)
abbrev encOutput := encList (encProd encIds encVec)

def query (B : Machine) (x : Input) (D : List ℕ) : Output :=
  let z := program x D
  let y := basic B z
  if accepts z y && decide (dot z.2.2 y < rationalFactor x.2.1 x.2.2.2.2.length)
    then [(D,y)] else []

theorem query_time (B : Machine) :
    ComputableInPolyTime (fun p : Input × List ℕ => query B p.1 p.2)
      (encProd encInput encIds) encOutput := by
  have hx := fst encInput encIds
  have hd := snd encInput encIds
  have hz := program_time hx hd
  have hy := (basic_time B).comp hz
  have hf := factor_time hx.snd'.fst' hx.snd'.snd'.snd'.snd'.length_list'
  have hc := rat_lt' (dot_time hz.snd'.snd' hy) hf
  exact (bool_and' (accepts_time hz hy) hc).ite (cons' (hd.prod hy) (const [])) (const [])

variable {n m N t : ℕ} {P : Site n m}

def vector (v : Site.Demand.Vector P) := (cols (P.rank+1) P.ne).elems.map v

def Violation (M : Demand P N) (A : Tails P t) (D : Deleted P) (v : Site.Demand.Vector P) : Prop :=
  Optimum (instanceLP M A D) v ∧ Witness M A D v ∧ ¬ M.Pass A D

theorem query_spec (B : Machine) (M : Demand P N) (A : Tails P t) (D : Deleted P) :
    (query B (input M A) (deleted D) = [] ∧ M.Pass A D) ∨
    ∃ v, query B (input M A) (deleted D) = [(deleted D,vector v)] ∧ Violation M A D v := by
  let T := instanceLP M A D
  let is := tests (P.rank+1) P.ne
  let js := cols (P.rank+1) P.ne
  let z := ordered T is js
  have he : program (input M A) (deleted D) = z := program_spec M A D
  have ht : (input M A).2.1 = t := rfl
  have hN : (input M A).2.2.2.2.length = N := List.length_ofFn
  simp only [query,he,ht,hN]
  by_cases hf : ∃ y, T.Fits y
  · obtain ⟨v,hv,ho⟩ := basic_result T is js B hf
    have ha := (accepts_spec T is js v).mpr ho.1
    simp only [z,hv,ha,Bool.true_and,value_spec,decide_eq_true_eq]
    by_cases h : T.value v < rationalFactor t N
    · right
      refine ⟨v,by rw [ite_eq_left h]; rfl,ho,?_⟩
      obtain ⟨hfeas,hlen⟩ := (instance_fits M A D _).mp ho.1
      have hc : (T.value v:ℝ) < (rationalFactor t N:ℝ) := Rat.cast_lt.mpr h
      rw [Table.cast,rationalFactor_eq,instance_cost] at hc
      exact ⟨⟨hfeas,hlen,hc⟩,fun hl => hc.not_ge (hl _ hfeas hlen)⟩
    left
    refine ⟨ite_eq_right h,?_⟩
    intro L hfeas hlen
    have hc := ho.2.2 (pack L) ((instance_fits M A D _).mpr ⟨hfeas,hlen⟩)
    rw [instance_cost,pack_spec] at hc
    rw [← rationalFactor_eq]
    exact (Rat.cast_le.mpr (le_of_not_gt h)).trans hc
  have ha : accepts z (basic B z) ≠ true := by
    intro h
    obtain ⟨u,hu⟩ := fits_of_accepts T is js _ h
    exact hf ⟨_,hu⟩
  left
  refine ⟨by simp [Bool.eq_false_iff.mpr ha],?_⟩
  intro L hfeas hlen
  exact (hf ⟨pack L,(instance_fits M A D _).mpr ⟨hfeas,hlen⟩⟩).elim

end ThinTrees.Runtime.Deletion
