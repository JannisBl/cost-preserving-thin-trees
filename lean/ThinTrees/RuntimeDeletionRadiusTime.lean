module

public import ThinTrees.RuntimeDeletionThresholdTime
public import ThinTrees.RuntimeDeletionRadius

@[expose] public section

/-! # Binary running time for the search over rational radii -/

namespace ThinTrees.Runtime.Deletion.Round
open Turing.MultiTapeTM ComputableInPolyTime
open DenseLP.Binary (encVec)
open LeafLP (encPair product_time)

variable {X : Type} {enc : X ↪ List Bool} {y : X → Data}
  {i c : X → ℕ}

theorem low_time (hy : ComputableInPolyTime y enc encData)
    (hi : ComputableInPolyTime i enc encUnary) (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun a => low (y a) (i a) (c a)) enc encRat :=
  rat_sub' (read_time hy (dist_time hc hi))
    (rat_div' (read_time hy (penalty_time.comp hi)) (const 2))

theorem high_time (hy : ComputableInPolyTime y enc encData)
    (hi : ComputableInPolyTime i enc encUnary) (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun a => high (y a) (i a) (c a)) enc encRat :=
  rat_add' (read_time hy (dist_time hc hi))
    (rat_div' (read_time hy (penalty_time.comp hi)) (const 2))

theorem points_time : ComputableInPolyTime points encData encVec := by
  have hl := product_time (range.comp (id' (encIn := encData)).fst'.fst') centers_time
  have hy := fst encData encPair
  have hp := snd encData encPair
  exact cons' scale_time (cons' (rat_mul' (const 2) scale_time)
    (listAppend' (mapWith (low_time hy hp.fst' hp.snd') id' hl)
      (mapWith (high_time hy hp.fst' hp.snd') id' hl)))

theorem candidates_time : ComputableInPolyTime candidates encData encVec := by
  have h := rat_div' (rat_add' (fst encRat encRat) (snd encRat encRat)) (const 2)
  have hs := fst encRat encRat
  have hr := snd encRat encRat
  have ht := decide_and (rat_le' hs hr) (rat_le' hr (rat_mul' (const 2) hs))
  exact filterWith ht scale_time
    (listAppend' points_time (h.map.comp (product_time points_time points_time)))

theorem survivors_time : ComputableInPolyTime survivors encData encIds := by
  have hy := id' (encIn := encData)
  have h := removed_time (fst encIds encUnary) (snd encIds encUnary)
  exact filterWith (bool_not.comp h) hy.snd'.fst' (range.comp hy.fst'.fst')

theorem edges_time : ComputableInPolyTime edges encData encIds := by
  have hy := fst encData encUnary
  have hp := listGetDWithInput hy.fst'.snd'.snd'.fst' (snd encData encUnary) (0,0)
  exact filterWith (live_time hy.snd'.fst' hp) id'
    (range.comp (id' (encIn := encData)).fst'.snd'.snd'.fst'.length_list')

theorem site_time (hy : ComputableInPolyTime y enc encData)
    (hi : ComputableInPolyTime i enc encUnary) (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun a => site (y a) (i a) (c a)) enc encWindow :=
  (low_time hy hi hc).prod ((low_time hy hi hc).prod (high_time hy hi hc))

theorem edge_time (hy : ComputableInPolyTime y enc encData)
    (hi : ComputableInPolyTime i enc encUnary) (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun a => edge (y a) (i a) (c a)) enc encWindow := by
  have hp := listGetDWithInput hy.fst'.snd'.snd'.fst' hi (0,0)
  have ha := low_time hy hp.fst' hc
  have hb := low_time hy hp.snd' hc
  have hu := high_time hy hp.fst' hc
  have hv := high_time hy hp.snd' hc
  simp only [edge,min_def,max_def]
  exact (ite_decide (rat_le' ha hb) ha hb).prod
    ((ite_decide (rat_le' hu hv) hu hv).prod (ite_decide (rat_le' ha hb) hb ha))

theorem charge_time {C : X → List ℕ} {r : X → ℚ} {w : X → ℕ → Window}
    (hC : ComputableInPolyTime C enc encIds)
    (hw : ComputableInPolyTime (fun p : X × ℕ => w p.1 p.2) (encProd enc encUnary) encWindow)
    (hr : ComputableInPolyTime r enc encRat) :
    ComputableInPolyTime (fun a => charge (C a) (w a) (r a)) enc encRat := by
  have hp := fst enc encUnary
  have ht := hr.comp hp
  have ha := decide_and (rat_le' hw.snd'.fst' ht) (rat_le' ht hw.snd'.snd')
  have hz := fst (encProd enc encUnary) encUnary
  have hj := snd (encProd enc encUnary) encUnary
  have he := rat_le' (hw.comp (hz.fst'.prod hj)).fst' (hw.comp hz).fst'
  have hf := filterWith he id' (hC.comp hp)
  have hd := rat_natCast.comp (unary_to_binary.comp hf.length_list')
  exact rat_sum.comp (mapWith (ite_decide ha (rat_div' (const 1) hd) (const 0)) id' hC)

theorem bill_time : ComputableInPolyTime (fun p : Data × ℚ => bill p.1 p.2)
    (encProd encData encRat) encRat := by
  let e := encProd encData encRat
  have h := fst e encUnary
  have hp := fst (encProd e encUnary) encUnary
  have hc := snd (encProd e encUnary) encUnary
  have hs := centers_time.comp h.fst'
  have hy := fst encData encRat
  have ht := rat_natCast.comp (unary_to_binary.comp hy.fst'.snd'.fst')
  have he := charge_time (w := fun p => edge p.1.1 p.2) hs
    (edge_time hp.fst'.fst' hp.snd' hc) h.snd'
  have hh := charge_time (w := fun p => site p.1.1 p.2) hs
    (site_time hp.fst'.fst' hp.snd' hc) h.snd'
  exact rat_add' (rat_sum.comp (mapWith he id' (edges_time.comp hy)))
    (rat_mul' ht (rat_sum.comp (mapWith hh id' (survivors_time.comp hy))))

theorem radius_time : ComputableInPolyTime radius encData encRat :=
  first_time 0 (rat_le' (fst _ _) (snd _ _)) candidates_time bill_time

end ThinTrees.Runtime.Deletion.Round
