module

public import ThinTrees.ExecSigningQuery
public import ThinTrees.ExecSigningWeightsTime
public import ThinTrees.ExecSigningLDLTime

@[expose] public section

/-! # Running time for generation of the one joint signing request -/

namespace ThinTrees.ExecSigning
open ThinTrees.Runtime RuntimeDet DenseLP.Binary
open Discrepancy.SigningData (encPair encRow)
open Turing.MultiTapeTM ComputableInPolyTime

theorem addresses_time {d : SiteData → ℕ} (hd : ComputableInPolyTime d encSite encUnary) :
    ComputableInPolyTime (fun l => addresses l d) encSites (encList encAddress) := by
  have hx := fst encSites encUnary
  have hi := snd encSites encUnary
  have hn := hd.comp (listGetDWithInput hx hi default)
  unfold addresses
  apply flatMapWithInput (range.comp (length_list encSite))
  exact mapWith (id' (encIn := encAddress)) hi (range.comp hn)

theorem rows_time : ComputableInPolyTime rows encSites (encList encAddress) :=
  addresses_time (snd encGraphData (encList encNat)).length_list'

theorem cols_time : ComputableInPolyTime cols encSites (encList encAddress) :=
  addresses_time (dim_time.comp (fst _ _))

theorem reindex_time :
    ComputableInPolyTime (fun p : Sites × ℕ => reindex p.1 p.2)
      (encProd encSites encUnary) Repacking.encTable := by
  have hx := fst encSites encUnary
  have hi := snd encSites encUnary
  have ha := listGetDWithInput hx hi default
  have hy := fst (encProd encSites encUnary) encUnary
  have hr := idxOfWithInput (rows_time.comp hy.fst') (hy.snd'.prod (snd _ _))
  exact ha.fst'.prod (ha.snd'.prod (listTabulate
    (g := fun (p : Sites × ℕ) j => (rows p.1).idxOf (p.2,j))
    ha.snd'.length_list' (unary_to_binary.comp hr)))

variable (P : DenseLP.Machine)
  {X : Type} {enc : X ↪ List Bool} {b : X → ℕ} {g : X → GraphData} {a : X → Mat}
  {l : X → Sites} {e i : X → Address}

theorem localValue_time (hb : ComputableInPolyTime b enc encUnary)
    (hl : ComputableInPolyTime l enc encSites) (he : ComputableInPolyTime e enc encAddress)
    (hi : ComputableInPolyTime i enc encAddress) :
    ComputableInPolyTime (fun x => localValue P (b x) (l x) (e x) (i x)) enc encPair := by
  have hg := (listGetDWithInput hl he.fst' default).fst'
  have hq := (weights_time P).comp (hg.prod hb)
  have hm := lap_time (dim_time.comp hg) hg hq
  exact ite_decide (hi.fst'.decide_eq' he.fst')
    (coord_time P hg hm (listGetDWithInput hq he.snd' 0) he.snd' hi.snd') (const (0,0))

theorem joint_time (hg : ComputableInPolyTime g enc encGraphData)
    (ha : ComputableInPolyTime a enc encMat) (hb : ComputableInPolyTime b enc encUnary)
    (hl : ComputableInPolyTime l enc encSites) (he : ComputableInPolyTime e enc encAddress) :
    ComputableInPolyTime (fun x => joint P (g x) (a x) (b x) (l x) (e x)) enc encRow := by
  have hr := (listGetDWithInput hl he.fst' default).snd'
  have hd := binary_min_unary' hg.snd'.length_list' (listGetDWithInput hr he.snd' 0)
  have hv := block_time P hg ha (const 1) hd
  have hx := fst enc encAddress
  exact listAppend' hv (mapWithInput
    (f := fun x => localValue P (b x) (l x) (e x)) (cols_time.comp hl)
    (localValue_time P (hb.comp hx) (hl.comp hx) (he.comp hx) (snd _ _)))

theorem generate_time :
    ComputableInPolyTime (generate P) encInput Repacking.encSigned := by
  have hx := fst ExecSites.encSigned Face.encTrees
  have hl := hx.snd'.snd'.snd'.fst'
  have hb := hx.snd'.snd'.fst'
  have hg := hx.fst'.fst'
  have ha := augment_time hg (snd _ _) hx.snd'.snd'.snd'.snd'
  have hr := listTabulate (g := fun (x : Input) i => reindex x.1.2.2.2.1 i)
    hl.length_list' (reindex_time.comp ((hl.comp (fst _ _)).prod (snd _ _)))
  have hy := fst encInput encAddress
  have hq := mapWithInput
    (f := fun (x : Input) => joint P x.1.1.1 (augment x.1.1.1 x.2 x.1.2.2.2.2)
      x.1.2.2.1 x.1.2.2.2.1) (rows_time.comp hl)
    (joint_time P (hg.comp hy) (ha.comp hy) (hb.comp hy) (hl.comp hy) (snd _ _))
  exact hx.fst'.prod (hx.snd'.fst'.prod (hr.prod (hb.prod hq)))

end ThinTrees.ExecSigning
