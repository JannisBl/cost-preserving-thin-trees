module

public import ThinTrees.ExecSearchData

@[expose] public section

/-! # Initial grid and acceptance test at arbitrary accuracy

Both ceilings needed for a trial have unary upper bounds. The initial
height uses the live support size. The precision for an individual level
depends quadratically on the level number and linearly on the original
reciprocal allowance. -/

namespace ThinTrees.Runtime.ExecSearch
open Turing.MultiTapeTM ComputableInPolyTime
open Marginal PrizeAlgorithm Finset
open PrizeSearch (liveMask live_time floor_time total total_time total_eq)

def heightOf (q : Job) :=
  let k := (Augmentation.edges (liveMask q.1)).length
  Nat.clog 2 (min (4*k*q.2.2) ⌈(4*k:ℚ)/q.2.1⌉₊)

def initial (q : Job) :=
  (List.range q.1.2.length).map fun i =>
    if (liveMask q.1).getD i false then ⌊(2:ℚ)^(heightOf q) * q.1.1.2.getD i 0⌋₊ else 0

def pass (q : Job) (s : List Bool) :=
  decide ((1-q.2.1)*total q.1 ≤ (Blocks.filterVec s q.1.2).sum)

def allowance (k j : ℕ) := 16*(j+1)^2*k

theorem height_time : ComputableInPolyTime heightOf encJob encUnary := by
  have h := id' (encIn := encJob)
  have hk := (Augmentation.edges_time.comp (live_time.comp h.fst')).length_list'
  have hc := unary_mul' (unary_mul' (const 4) hk) h.snd'.snd'
  have ht := rat_mul' (const 4) (rat_natCast.comp (unary_to_binary.comp hk))
  have hn := RuntimeThreshold.ceil_time.comp (rat_div' ht h.snd'.fst')
  exact (unary_clog_const 2).comp (binary_min_unary' hc hn)

theorem initial_time : ComputableInPolyTime initial encJob (encList encNat) := by
  have h := fst encJob encUnary
  have hi := snd encJob encUnary
  have hm := rat_mul' (rat_pow' (const 2) (height_time.comp h))
    (listGetDWithInput h.fst'.fst'.snd' hi 0)
  apply mapWithInput (range.comp (id' (encIn := encJob)).fst'.snd'.length_list')
  exact (bitsGetDWithInput (live_time.comp h.fst') hi false).ite (floor_time.comp hm) (const 0)

theorem pass_time : ComputableInPolyTime (fun p => pass p.1 p.2)
    (encProd encJob encBits) encBool := by
  have h := fst encJob encBits
  exact rat_le' (rat_mul' (rat_sub' (const 1) h.snd'.fst') (total_time.comp h.fst'))
    (rat_sum.comp (Blocks.filter_time (snd _ _) h.fst'.snd'))

theorem allowance_time : ComputableInPolyTime (fun p => allowance p.1 p.2)
    (encProd encUnary encUnary) encUnary := by
  have hj := unary_succ.comp (snd encUnary encUnary)
  exact unary_mul' (unary_mul' (const 16) ((unary_pow 2).comp hj)) (fst _ _)

theorem accuracy_time : ComputableInPolyTime (fun p => accuracy p.1 p.2)
    (encProd encRat encUnary) encRat := by
  have hj := rat_natCast.comp (unary_to_binary.comp (snd encRat encUnary))
  exact rat_div' (fst _ _) (rat_mul' (const 16) (rat_pow' (rat_add' hj (const 1)) (const 2)))

variable {n m : ℕ} (G : Graph n m) (d p : QVector m) (η : ℚ) (k : ℕ)

theorem height_eq (hk : η⁻¹ ≤ (k:ℚ)) :
    heightOf ((point G d,List.ofFn p),η,k) = height η (live p d).card := by
  simp only [heightOf,PrizeSearch.live_eq,Augmentation.edges_mask,List.length_map,Finset.length_sort,height]
  congr 1
  apply min_eq_right
  apply Nat.ceil_le.mpr
  rw [div_eq_mul_inv]
  push_cast
  gcongr

theorem initial_eq (hk : η⁻¹ ≤ (k:ℚ)) :
    initial ((point G d,List.ofFn p),η,k) =
      List.ofFn (start p d (height η (live p d).card)) := by
  simp only [initial,List.length_ofFn,tabulate_eq,PrizeSearch.live_eq,height_eq G d p η k hk]
  simp only [point,mask_lookup,decide_eq_true_eq,lookup]
  rfl

theorem pass_eq (s : Label m) :
    pass ((point G d,List.ofFn p),η,k) (maskOf s) = accepts p d η s := by
  simp only [pass,total_eq,Blocks.filter_eq,List.sum_ofFn,accepts,CostLP.restrict]
  rw [← Finset.sum_filter]
  simp

theorem allowance_spec (hk : η⁻¹ ≤ (k:ℚ)) (j : ℕ) :
    (accuracy η j)⁻¹ ≤ (allowance k j : ℚ) := by
  rw [accuracy,inv_div,div_eq_mul_inv,allowance]
  push_cast
  gcongr

end ThinTrees.Runtime.ExecSearch
