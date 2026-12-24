module

public import ThinTrees.RuntimeDeletionRadiusTime
public import ThinTrees.RuntimeDeletionScore

@[expose] public section

/-! # Evaluating greedy permutation scores in binary -/

namespace ThinTrees.Runtime.Deletion.Round
open Turing.MultiTapeTM ComputableInPolyTime

variable {X : Type} {enc : X ↪ List Bool} {y : X → Data}
  {C S : X → List ℕ} {r : X → ℚ} {z a : X → ℕ} {w : X → ℕ → Window}

theorem active_time (hC : ComputableInPolyTime C enc encIds)
    (hr : ComputableInPolyTime r enc encRat)
    (hw : ComputableInPolyTime (fun p : X × ℕ => w p.1 p.2) (encProd enc encUnary) encWindow) :
    ComputableInPolyTime (fun i => active (C i) (r i) (w i)) enc encIds :=
  filterWith (rat_le' hw.fst' (hr.comp (fst enc encUnary))) id' hC

theorem fee_time (hr : ComputableInPolyTime r enc encRat)
    (hz : ComputableInPolyTime z enc encUnary)
    (hw : ComputableInPolyTime (fun p : X × ℕ => w p.1 p.2) (encProd enc encUnary) encWindow) :
    ComputableInPolyTime (fun p : X × ℕ => (fee (r p.1) (z p.1) (w p.1) p.2:ℚ))
      (encProd enc encUnary) encRat := by
  have h := hr.comp (fst enc encUnary)
  have ht := decide_and (rat_le' hw.snd'.fst' h) (rat_le' h hw.snd'.snd')
  exact rat_natCast.comp (unary_to_binary.comp
    (ite_decide ht (hz.comp (fst enc encUnary)) (const 0)))

theorem contribution_time (hC : ComputableInPolyTime C enc encIds)
    (hS : ComputableInPolyTime S enc encIds) (hr : ComputableInPolyTime r enc encRat)
    (hz : ComputableInPolyTime z enc encUnary)
    (hw : ComputableInPolyTime (fun p : X × ℕ => w p.1 p.2) (encProd enc encUnary) encWindow)
    (ha : ComputableInPolyTime a enc encUnary) :
    ComputableInPolyTime (fun i => contribution (C i) (S i) (r i) (z i) (w i) (a i)) enc encRat := by
  have hl := active_time hC hr hw
  have hf := fee_time hr hz hw
  have hp := allWith (removed_time (fst encIds encUnary) (snd encIds encUnary)) hS hl
  have hb := rat_div' (rat_sum.comp (mapWith hf id' hl))
    (rat_natCast.comp (unary_to_binary.comp hl.length_list'))
  exact hp.ite ((removed_time hl ha).ite (hf.comp (id'.prod ha)) hb) (const 0)

theorem score_time (hy : ComputableInPolyTime y enc encData)
    (hr : ComputableInPolyTime r enc encRat) (hS : ComputableInPolyTime S enc encIds)
    (ha : ComputableInPolyTime a enc encUnary) :
    ComputableInPolyTime (fun i => score (y i) (r i) (S i) (a i)) enc encRat := by
  have h := fst enc encUnary
  have hp := fst (encProd enc encUnary) encUnary
  have hc := snd (encProd enc encUnary) encUnary
  have hC := centers_time.comp (hy.comp h)
  have ht := (hy.comp h).fst'.snd'.fst'
  have he := contribution_time (w := fun p : X × ℕ => edge (y p.1) p.2)
    hC (hS.comp h) (hr.comp h) (const 1)
    (edge_time ((hy.comp h).comp hp) hp.snd' hc) (ha.comp h)
  have hh := contribution_time (w := fun p : X × ℕ => site (y p.1) p.2)
    hC (hS.comp h) (hr.comp h) ht
    (site_time ((hy.comp h).comp hp) hp.snd' hc) (ha.comp h)
  exact rat_add' (rat_sum.comp (mapWith he id' (edges_time.comp hy)))
    (rat_sum.comp (mapWith hh id' (survivors_time.comp hy)))

end ThinTrees.Runtime.Deletion.Round
