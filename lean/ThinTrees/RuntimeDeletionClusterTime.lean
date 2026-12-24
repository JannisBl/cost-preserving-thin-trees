module

public import ThinTrees.RuntimeDeletionCluster

@[expose] public section

/-! # Binary running time of the two-shore extraction -/

namespace ThinTrees.Runtime.Deletion.Round
open Turing.MultiTapeTM ComputableInPolyTime

variable {X : Type} {enc : X ↪ List Bool} {y : X → Data} {i : X → ℕ}

theorem cluster_time (hy : ComputableInPolyTime y enc encData)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => cluster (y x) (i x)) enc encUnary := by
  have h := fst enc encUnary
  have hw := active_time (w := fun x : X => site (y x) (i x))
    (centers_time.comp hy) (radius_time.comp hy)
    (site_time (hy.comp h) (hi.comp h) (snd enc encUnary))
  exact ite_decide (hw.length_list'.decide_eq' (const 0)) (const 0)
    (unary_succ.comp (first_perm_time hw (arrange_time.comp hy)))

theorem omitted_time (hy : ComputableInPolyTime y enc encData)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => omitted (y x) (i x)) enc encBool := by
  have hc := cluster_time hy hi
  exact ite_decide (hc.decide_eq' (const 0)) (const false)
    (rat_lt' (radius_time.comp hy) (high_time hy hi (unary_sub' hc (const 1))))

theorem newly_time (hy : ComputableInPolyTime y enc encData)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => newly (y x) (i x)) enc encBool :=
  bool_and' (bool_not.comp (removed_time hy.snd'.fst' hi)) (omitted_time hy hi)

theorem retained_time : ComputableInPolyTime retained encData encIds := by
  have hy := fst encData encUnary
  have hp := listGetDWithInput (terms_time.comp hy) (snd encData encUnary) (0,0)
  have ht := bool_or' (newly_time hy hp.fst') (newly_time hy hp.snd')
  exact filterWith (bool_not.comp ht) id' (longer_time distances_time threshold_time)

theorem pairs_time : ComputableInPolyTime pairs encData encPairs := by
  have hy := fst encData encUnary
  have hp := listGetDWithInput (terms_time.comp hy) (snd encData encUnary) (0,0)
  exact mapWith ((cluster_time hy hp.fst').prod (cluster_time hy hp.snd')) id' retained_time

theorem colors_time : ComputableInPolyTime colors encData encBits :=
  paint_time pairs_time (unary_succ.comp (id' (encIn := encData)).fst'.fst')

theorem shore_time {b : X → Bool} (hy : ComputableInPolyTime y enc encData)
    (hb : ComputableInPolyTime b enc encBool) :
    ComputableInPolyTime (fun x => shore (y x) (b x)) enc encIds := by
  have h := fst enc encUnary
  have hi := snd enc encUnary
  have hp := hy.comp h
  have hc := bitsGetDWithInput (colors_time.comp hp) (cluster_time hp hi) false
  have ht := decide_and ((omitted_time hp hi).decide_ne (const true))
    (hc.decide_eq' (hb.comp h))
  exact filterWith ht id' (survivors_time.comp hy)

theorem split_time : ComputableInPolyTime split encData (encProd encIds encIds) := by
  have hy := id' (encIn := encData)
  have hb := unary_le' (shore_time hy (const true)).length_list'
    (shore_time hy (const false)).length_list'
  exact (shore_time hy hb).prod (shore_time hy (bool_not.comp hb))

end ThinTrees.Runtime.Deletion.Round
