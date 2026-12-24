module

public import ThinTrees.RuntimeDeletionOrient
public import ThinTrees.SiteVerdict

@[expose] public section

/-! # Integer checks for small parameter values

The controller stops if the preliminary numerical test fails or the
two proposed shores fail the exact integer check. A certificate of
success cannot rely on the asymptotic threshold being known.
-/

namespace ThinTrees.Runtime.Deletion.Guard
open Turing.MultiTapeTM ComputableInPolyTime
open Orient (Quotient encQuotient)
open Round (ids ids_range ids_length mem_ids removed_ids)

theorem gate_time : ComputableInPolyTime Refined.gate encUnary encBool := by
  have ht := id' (encIn := encUnary)
  have hh := up_time 7 8
  have hk := unary_mul' (const 4) (up_time 1 3)
  have h := (Time.Poly.id.pow 2).unary
  exact decide_and (unary_lt' (const 0) ht) (decide_and
    (unary_le' (unary_mul' (const 200) hh) ht)
    (unary_le' (unary_mul' (h.comp hk) ht) (h.comp hh)))

def apart (U W : List ℕ) := U.all fun i => !(removed W i)
def outside (g : Quotient) (U W : List ℕ) :=
  ((List.range g.1).filter fun i => !(removed U i || removed W i)).length

def between (g : Quotient) (U W : List ℕ) :=
  ((List.range g.2.length).filter fun i =>
    let p := g.2.getD i (0,0)
    (removed U p.1 && removed W p.2) || (removed W p.1 && removed U p.2)).length

def valid (g : Quotient) (t : ℕ) (U W : List ℕ) :=
  apart U W && decide (1 ≤ U.length ∧ U.length ≤ W.length ∧
    (between g U W + t*(outside g U W-1)) * up U.length 1 4 < up t 7 8 * U.length)

section Time

variable {X : Type} {enc : X ↪ List Bool} {g : X → Quotient} {U W : X → List ℕ} {t : X → ℕ}

theorem apart_time (hu : ComputableInPolyTime U enc encIds)
    (hw : ComputableInPolyTime W enc encIds) :
    ComputableInPolyTime (fun x => apart (U x) (W x)) enc encBool :=
  allWith (bool_not.comp (removed_time (fst encIds encUnary) (snd encIds encUnary))) hw hu

theorem outside_time (hg : ComputableInPolyTime g enc encQuotient)
    (hu : ComputableInPolyTime U enc encIds) (hw : ComputableInPolyTime W enc encIds) :
    ComputableInPolyTime (fun x => outside (g x) (U x) (W x)) enc encUnary := by
  have h := fst enc encUnary
  have hi := snd enc encUnary
  have ht := bool_or' (removed_time (hu.comp h) hi) (removed_time (hw.comp h) hi)
  exact (filterWith (bool_not.comp ht) id' (range.comp hg.fst')).length_list'

theorem between_time (hg : ComputableInPolyTime g enc encQuotient)
    (hu : ComputableInPolyTime U enc encIds) (hw : ComputableInPolyTime W enc encIds) :
    ComputableInPolyTime (fun x => between (g x) (U x) (W x)) enc encUnary := by
  have h := fst enc encUnary
  have hp := listGetDWithInput (hg.snd'.comp h) (snd enc encUnary) (0,0)
  have ht := bool_or' (bool_and' (removed_time (hu.comp h) hp.fst') (removed_time (hw.comp h) hp.snd'))
    (bool_and' (removed_time (hw.comp h) hp.fst') (removed_time (hu.comp h) hp.snd'))
  exact (filterWith ht id' (range.comp hg.snd'.length_list')).length_list'

theorem valid_time (hg : ComputableInPolyTime g enc encQuotient)
    (ht : ComputableInPolyTime t enc encUnary) (hu : ComputableInPolyTime U enc encIds)
    (hw : ComputableInPolyTime W enc encIds) :
    ComputableInPolyTime (fun x => valid (g x) (t x) (U x) (W x)) enc encBool := by
  have hn := hu.length_list'
  have ho := unary_sub' (outside_time hg hu hw) (const 1)
  have h := unary_add' (between_time hg hu hw) (unary_mul' ht ho)
  have hr := unary_lt' (unary_mul' h ((up_time 1 4).comp hn))
    (unary_mul' ((up_time 7 8).comp ht) hn)
  exact bool_and' (apart_time hu hw) (decide_and (unary_le' (const 1) hn)
    (decide_and (unary_le' hn hw.length_list') hr))

end Time

section Spec

variable {n m : ℕ} (P : Site n m) (t : ℕ) (U W : Finset (Fin (P.rank+1)))

theorem apart_spec : apart (ids U) (ids W) = true ↔ Disjoint U W := by
  rw [apart,List.all_eq_true,Finset.disjoint_left]
  constructor
  · intro h i hi
    simpa [← Bool.not_eq_true] using h i.val ((mem_ids _ _).mpr hi)
  intro h i hi
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
  simpa [← Bool.not_eq_true] using h (Round.mem_enum.mp hj)

theorem outside_spec : outside (graph P.H) (ids U) (ids W) = (U ∪ W)ᶜ.card := by
  have h : (U ∪ W)ᶜ = Finset.univ.filter (fun i => i ∉ U ∧ i ∉ W) := by ext; simp
  rw [outside,show (graph P.H).1 = P.rank+1 from rfl,h,← ids_length]
  congr 1
  exact ids_range _ _ (fun i => by simp [← Bool.not_eq_true])

theorem between_spec : between (graph P.H) (ids U) (ids W) = (P.between U W).card := by
  rw [between,show (graph P.H).2.length = P.ne from List.length_ofFn,← ids_length]
  congr 1
  apply ids_range
  intro i
  simp only [graph,lookup,Bool.or_eq_true,Bool.and_eq_true,removed_ids]

theorem valid_spec : valid (graph P.H) t (ids U) (ids W) = true ↔ P.Test t (tau t) U W := by
  rw [← Refined.checkShores_spec]
  simp only [valid,Bool.and_eq_true,apart_spec,outside_spec,between_spec,ids_length,
    Refined.checkShores,decide_eq_true_eq]

end Spec
end ThinTrees.Runtime.Deletion.Guard
