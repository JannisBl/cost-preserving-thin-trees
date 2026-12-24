module

public import ThinTrees.RuntimeEllipsoidController
public import ThinTrees.RuntimeEllipsoidCollect
public import ThinTrees.MarginalSubsystem
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy

@[expose] public section

/-! # Binary implementations of the ellipsoid controllers

This file completes the marginal transcript by reducing to the distinct
columns used in the final LP. See `collect_time` for the adaptive loop and
`test_time` and `optimize_time` for the two weak optimization controllers.
-/

namespace ThinTrees.RuntimeEllipsoid
open Turing.MultiTapeTM ComputableInPolyTime
open Marginal (QVector Label)

def columns (x : Vec) (A : Labels) : Labels :=
  (if stopped x A then A.filter (matchesTarget x) else A).dedup

theorem columns_spec {m : ℕ} (x : QVector m) (A : List (Label m)) :
    ∃ L : List (Label m), L.Nodup ∧ L.toFinset = Marginal.columns x A ∧
      columns (List.ofFn x) (A.map label) = L.map label := by
  simp only [columns, stopped_spec, Marginal.columns]
  split
  · refine ⟨(A.filter (matchesTarget (List.ofFn x) ∘ label)).dedup, List.nodup_dedup _, ?_, ?_⟩
    · rw [List.toFinset_dedup, List.toFinset_filter]
      ext i
      simp only [Finset.mem_filter, Function.comp_apply, matchesTarget_label]
    · rw [List.filter_map, List.dedup_map_of_injective label_injective]
  · exact ⟨A.dedup, List.nodup_dedup _, List.toFinset_dedup,
      List.dedup_map_of_injective label_injective _⟩

theorem columns_time {X : Type} {enc : X ↪ List Bool} {x : X → Vec} {A : X → Labels}
    (hx : ComputableInPolyTime x enc encVec) (hA : ComputableInPolyTime A enc encLabels) :
    ComputableInPolyTime (fun i => columns (x i) (A i)) enc encLabels :=
  ((stopped_time hx hA).ite (filterWithInput (test := fun i => matchesTarget (x i)) hA
    (matchesTarget_time (hx.comp (fst _ _)) (snd _ _))) hA).dedup

end ThinTrees.RuntimeEllipsoid
