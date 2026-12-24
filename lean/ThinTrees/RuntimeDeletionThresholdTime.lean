module

public import ThinTrees.RuntimeDeletionThreshold

@[expose] public section

/-! # Binary running time for threshold selection -/

namespace ThinTrees.Runtime.Deletion.Round
open Turing.MultiTapeTM ComputableInPolyTime
open DenseLP.Binary (encVec)
open LeafLP (encPair)

variable {X : Type} {enc : X ↪ List Bool} {y : X → Data}

theorem read_time {j : X → Code} (hy : ComputableInPolyTime y enc encData)
    (hj : ComputableInPolyTime j enc encCode) :
    ComputableInPolyTime (fun i => read (y i) (j i)) enc encRat := by
  have hz := (zip encCode encRat).comp
    ((columns_time hy.fst'.fst' hy.fst'.snd'.snd'.fst'.length_list').prod hy.snd'.snd')
  have hp := snd encCode (encProd encCode encRat)
  have he := ite_decide (hp.fst'.decide_eq' (fst encCode (encProd encCode encRat))) hp.snd' (const 0)
  exact rat_sum.comp (mapWith he hj hz)

theorem terms_time : ComputableInPolyTime terms encData encPairs := by
  have hy := fst encData encPair
  have hp := snd encData encPair
  have hi := switch_time hy.fst' hy.snd'.fst' hp.fst'
  have hj := switch_time hy.fst' hy.snd'.fst' hp.snd'
  exact mapWith (hi.prod hj) id' (id' (encIn := encData)).fst'.snd'.snd'.snd'.snd'

theorem centers_time : ComputableInPolyTime centers encData encIds := by
  have hy := id' (encIn := encData)
  have hp := snd encUnary encPair
  have hi := fst encUnary encPair
  have ht := decide_or (hp.fst'.decide_eq' hi) (hp.snd'.decide_eq' hi)
  have hh := anyWith ht (snd encData encUnary) (terms_time.comp (fst encData encUnary))
  exact filterWith hh id' (range.comp hy.fst'.fst')

theorem distances_time : ComputableInPolyTime distances encData encVec := by
  have hp := snd encData encPair
  exact mapWith (read_time (fst encData encPair) (dist_time hp.fst' hp.snd')) id' terms_time

theorem longer_time {l : X → List ℚ} {i : X → ℕ} (hl : ComputableInPolyTime l enc encVec)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a => longer (l a) (i a)) enc encIds := by
  have h := fst enc encUnary
  exact filterWith (rat_le' ((listGetDWithInput hl hi 0).comp h)
    (listGetDWithInput (hl.comp h) (snd enc encUnary) 0)) id' (range.comp hl.length_list')

theorem mark_time {l : X → List ℚ} {i : X → ℕ} (hl : ComputableInPolyTime l enc encVec)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a => mark (l a) (i a)) enc encRat :=
  rat_mul' (rat_neg' (rat_natCast.comp (unary_to_binary.comp (longer_time hl hi).length_list')))
    (listGetDWithInput hl hi 0)

theorem threshold_time : ComputableInPolyTime threshold encData encUnary :=
  first_time 0 (unary_le' (fst _ _) (snd _ _)) (range.comp distances_time.length_list')
    (mark_time (distances_time.comp (fst encData encUnary)) (snd encData encUnary))

theorem scale_time : ComputableInPolyTime scale encData encRat :=
  rat_div' (listGetDWithInput distances_time threshold_time 0) (const 8)

end ThinTrees.Runtime.Deletion.Round
