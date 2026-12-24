module

public import ThinTrees.RuntimeDeletionPartition

@[expose] public section

/-! # Time for initial target optimization and all transfers -/

namespace ThinTrees.Runtime.Deletion.Partition
open Turing.MultiTapeTM ComputableInPolyTime Rank

theorem optimum_time : ComputableInPolyTime optimum encPacking encIntBin := by
  have hp := id' (encIn := encPacking)
  have hm := hp.snd'.snd'.snd'.snd'.length_list'
  have hu := binary_mul' (binary_add' hp.snd'.fst' hp.snd'.snd'.fst') (unary_to_binary.comp hm)
  have h := fst encPacking encBits
  have hf := packValue_time.comp (h.fst'.prod
    (h.snd'.snd'.snd'.fst'.prod (h.snd'.snd'.snd'.snd'.prod (snd encPacking encBits))))
  exact minValue_time (X := Packing) (enc := encPacking)
    (f := fun x s => packValue (x.1,x.2.2.2.1,x.2.2.2.2,s)) hm hu hf

abbrev encPair := encProd encIntBin encPacking

theorem raw_time : ComputableInPolyTime (fun p : ℤ × Packing => raw p.1 p.2)
    encPair encPacking := by
  have hp := snd encIntBin encPacking
  have hl := hp.snd'.snd'.snd'.fst'
  have hh := fst encPair encUnary
  have hj := snd encPair encUnary
  have hq := Transfer.send_time.comp (hh.snd'.prod hj)
  have ht := intBin_le' hh.fst' (optimum_time.comp hq)
  have hs := filterWith ht id' (range.comp hl.length_list')
  exact Transfer.send_time.comp (hp.prod ((headD 0).comp hs))

theorem step_time : ComputableInPolyTime (fun p : ℤ × Packing => step p.1 p.2)
    encPair encPacking := by
  have hp := snd encIntBin encPacking
  have hl := encoding_length encPacking
  exact ite_decide (unary_le' (hl.comp raw_time) (hl.comp hp)) raw_time hp

theorem start_time : ComputableInPolyTime start encArgs encPacking := by
  have hg := fst encGraphData encUnary
  have ht := snd encGraphData encUnary
  have hm := hg.snd'.length_list'
  have h0 := (bitsReplicate false).comp hm
  exact hg.prod ((unary_to_binary.comp ht).prod ((const 1).prod
    ((ComputableInPolyTime.replicate ht h0).prod (ComputableInPolyTime.replicate hm (const 1)))))

theorem no_growth (z : ℤ) (p : Packing) :
    (encPacking (step z p)).length ≤ (encPacking p).length + 0 := by
  unfold step
  split <;> first | assumption | exact le_rfl

theorem traverse_time {z : Args → ℤ} {p : Args → Packing}
    (hz : ComputableInPolyTime z encArgs encIntBin) (hp : ComputableInPolyTime p encArgs encPacking) :
    ComputableInPolyTime (fun a => ((step (z a))^[a.1.2.length] (p a)).2.2.2.1)
      encArgs (encList encBits) := by
  have hg := fst encGraphData encUnary
  have h := iterateWith_of_bounded_growth (step := step) hz hg.snd'.length_list' hp
    step_time (PolyBounded.const 0) (fun x => no_growth (z x))
  exact h.snd'.snd'.snd'.fst'

theorem finish_time {p : Args → List (List Bool)}
    (hp : ComputableInPolyTime p encArgs (encList encBits)) :
    ComputableInPolyTime (fun a => (p a).map fun I => Rank.greedy forest ((a.1,[]),I))
      encArgs (encList encBits) := by
  exact mapWith (greedy_time forest_time) ((fst encGraphData encUnary).prod (const [])) hp

theorem solve_time : ComputableInPolyTime solve encArgs (encList encBits) := by
  unfold solve
  apply finish_time
  exact traverse_time (z := fun a => optimum (start a)) (optimum_time.comp start_time) start_time

end ThinTrees.Runtime.Deletion.Partition
