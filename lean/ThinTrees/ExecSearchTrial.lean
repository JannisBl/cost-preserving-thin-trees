module

public import ThinTrees.ExecSearchLevels

@[expose] public section

/-! # One guessed value of the light-spanner bound

Zero prize needs no query. A large element on the support guarantees
the entire prize by itself. Only the remaining branch runs the grid. -/

namespace ThinTrees.Runtime.ExecSearch
open Turing.MultiTapeTM ComputableInPolyTime
open Marginal PrizeAlgorithm Finset ExecOracle
open PrizeSearch (total total_time total_eq heavyMask heavy_time heavy_eq
  singletonOf singleton_time singleton_eq)

def trial (inc : Increment) (o : Test) (x : Trial) :=
  let q := x.1.1
  if decide (total q = 0) then List.replicate q.2.length false
  else if decide ((Augmentation.edges (heavyMask q)).length = 0) then
    levels inc o (x,heightOf x.1,initial x.1)
  else singletonOf (heavyMask q)

variable {inc : Increment}

theorem trial_time (hi : Relative inc encRequest encBits) :
    Relative (trial inc) encTrial encBits := by
  have h := id' (encIn := encTrial)
  have hq := h.fst'.fst'
  have hH := heavy_time.comp hq
  have hl := (levels_time hi).pre
    (h.prod ((height_time.comp h.fst').prod (initial_time.comp h.fst')))
  exact Relative.branch (rat_eq' (total_time.comp hq) (const 0))
    (.pure ((bitsReplicate false).comp hq.snd'.length_list'))
    (.branch ((Augmentation.edges_time.comp hH).length_list'.decide_eq' (const 0))
      hl (.pure (singleton_time.comp hH)))

variable {Λ n m : ℕ} {A : ∀ m, Half m Λ} {G : Graph (n+1) m}
  {T : Label m} {η : ℚ} {k : ℕ}

theorem trial_eq (hi : Implements A inc) (hw : ∀ v, v ∈ walk G T)
    (he : 0 < η) (hk : η⁻¹ ≤ (k:ℚ)) (d p : QVector m) (o : Test) (i : ℕ) :
    trial inc o (((point G d,List.ofFn p),η,k),maskOf T,i) =
      maskOf (((A m).trial G (walk G T) p d η (2^i)).run (fun I => o (maskOf I))) := by
  simp only [trial,total_eq,List.length_ofFn,heavy_eq,Augmentation.edges_mask,
    List.length_map,Finset.length_sort,height_eq G d p η k hk,initial_eq G d p η k hk,
    decide_eq_true_eq,Half.trial]
  by_cases hz : value p d = 0
  · simp [hz,MoveSearch.Plan.run,maskOf]
  rw [ite_eq_right hz,ite_eq_right hz]
  by_cases hh : (large p d).Nonempty
  · rw [ite_eq_right (ne_of_gt (card_pos.mpr hh)),dite_eq_left hh,singleton_eq _ hh]
    rfl
  rw [dite_eq_right hh,ite_eq_left (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hh))]
  exact levels_eq hi hw he hk d p o i _ _

end ThinTrees.Runtime.ExecSearch
