module

public import ThinTrees.RuntimeDeletionArrange
public import ThinTrees.RuntimeDeletionScoreTime

@[expose] public section

/-! # Running time of the permutation updates -/

namespace ThinTrees.Runtime.Deletion.Round
open Turing.MultiTapeTM ComputableInPolyTime

variable {X : Type} {enc : X ↪ List Bool} {p : X → List ℕ} {a b : X → ℕ}

theorem exchange_time (hp : ComputableInPolyTime p enc encIds)
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => exchange (p x) (a x) (b x)) enc encIds := by
  have h := fst enc encUnary
  have i := snd enc encUnary
  have u := ha.comp h
  have v := hb.comp h
  exact mapWith (listGetDWithInput (hp.comp h)
    (ite_decide (i.decide_eq' u) v (ite_decide (i.decide_eq' v) u i)) 0)
    id' (range.comp hp.length_list')

theorem first_perm_time {l : X → List ℕ} (hl : ComputableInPolyTime l enc encIds)
    (hp : ComputableInPolyTime p enc encIds) :
    ComputableInPolyTime (fun x => first (l x) (atIndex (p x)) 0) enc encUnary :=
  first_time 0 (unary_le' (fst _ _) (snd _ _)) hl
    (rat_natCast.comp (unary_to_binary.comp (listGetDWithInput
      (hp.comp (fst enc encUnary)) (snd enc encUnary) 0)))

abbrev encStep := encProd encData encState

theorem next_time : ComputableInPolyTime (fun p : Data × State => next p.1 p.2)
    encStep encState := by
  have hy := fst encData encState
  have hs := snd encData encState
  have h := fst encStep encUnary
  have i := snd encStep encUnary
  have hscore := score_time (hy.comp h) (radius_time.comp (hy.comp h)) (hs.fst'.comp h) i
  have ha := first_time (f := fun p : Data × State => score p.1 (radius p.1) p.2.1)
    0 (unary_le' (fst _ _) (snd _ _)) hs.fst' hscore
  have hb := first_perm_time hs.fst' hs.snd'
  have hrest := filterWith (decide_ne (snd encUnary encUnary) (fst encUnary encUnary)) ha hs.fst'
  exact ite_decide (hs.fst'.length_list'.decide_eq' (const 0)) hs
    (hrest.prod (exchange_time hs.snd' ha hb))

theorem capacity_poly : Time.Poly capacity := by
  unfold capacity
  repeat' first | exact Time.Poly.id | exact Time.Poly.const _ |
    apply Time.Poly.mul | apply Time.Poly.add

theorem step_time : ComputableInPolyTime (fun p : Data × State => step p.1 p.2)
    encStep encState :=
  ite_decide (unary_le' ((encoding_length encState).comp next_time)
    (capacity_poly.unary.comp (fst encData encState).fst'.fst')) next_time (snd _ _)

theorem arrange_time : ComputableInPolyTime arrange encData encIds := by
  have hy := id' (encIn := encData)
  have hi := centers_time.prod (range.comp hy.fst'.fst')
  have hc := capacity_poly.unary.comp hy.fst'.fst'
  refine (iterateWith_of_bounded_growth (step := step) hy centers_time.length_list' hi
    step_time hc.polyBounded ?_).snd'
  intro y s
  unfold step
  dsimp only
  split
  · exact le_trans (by assumption) (Nat.le_add_left _ _)
  · exact Nat.le_add_right _ _

end ThinTrees.Runtime.Deletion.Round
