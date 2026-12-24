module

public import ThinTrees.ExecTemplateRowTime
public import ThinTrees.ExecTemplateList

@[expose] public section

/-! # Polynomial time for the full ordered scan -/

namespace ThinTrees.ExecTemplate
open ThinTrees.Runtime Runtime.Halving RuntimeThreshold Marginal
open Midpoint Midpoint.Program RuntimeEntropy.ChartOrder
open RuntimeEllipsoid (vector)
open Turing.MultiTapeTM ComputableInPolyTime

theorem entriesNn_time : ComputableInPolyTime entriesNn encForm (encList encTemplate) := by
  unfold entriesNn
  apply flatMapWithInput (range.comp (width_time (id' (encIn := encForm))))
  apply flatMapWithInput (range.comp (width_time (fst encForm encUnary)))
  have h := id' (encIn := (encProd (encProd encForm encUnary) encUnary))
  exact cons' (makeNn_time h.fst'.fst' h.fst'.snd' h.snd') (const [])

theorem entriesTri_time : ComputableInPolyTime entriesTri encForm (encList encTemplate) := by
  unfold entriesTri
  apply flatMapWithInput (range.comp (width_time (id' (encIn := encForm))))
  apply flatMapWithInput (range.comp (width_time (fst encForm encUnary)))
  apply flatMapWithInput (range.comp (width_time (fst (encProd encForm encUnary) encUnary).fst'))
  have h := id' (encIn := (encProd (encProd (encProd encForm encUnary) encUnary) encUnary))
  exact cons' (makeTri_time h.fst'.fst'.fst' h.fst'.fst'.snd' h.fst'.snd' h.snd') (const [])

theorem entriesDiameter_time : ComputableInPolyTime entriesDiameter encForm (encList encTemplate) := by
  unfold entriesDiameter
  apply flatMapWithInput (range.comp (width_time (id' (encIn := encForm))))
  apply flatMapWithInput (range.comp (width_time (fst encForm encUnary)))
  have h := id' (encIn := (encProd (encProd encForm encUnary) encUnary))
  exact cons' (makeDiameter_time h.fst'.fst' h.fst'.snd' h.snd') (const [])

theorem entriesLower_time : ComputableInPolyTime entriesLower encForm (encList encTemplate) := by
  unfold entriesLower
  apply flatMapWithInput (range.comp (count_time (id' (encIn := encForm))))
  have h := id' (encIn := (encProd encForm encUnary))
  exact cons' (makeLower_time h.fst' h.snd') (const [])

theorem entriesPrize_time : ComputableInPolyTime entriesPrize encForm (encList encTemplate) := by
  unfold entriesPrize
  apply flatMapWithInput (range.comp (count_time (id' (encIn := encForm))))
  have h := id' (encIn := (encProd encForm encUnary))
  exact cons' (makePrize_time h.fst' h.snd') (const [])

theorem entriesEdge_time : ComputableInPolyTime entriesEdge encForm (encList encTemplate) := by
  unfold entriesEdge
  apply flatMapWithInput (range.comp (count_time (id' (encIn := encForm))))
  have h := id' (encIn := (encProd encForm encUnary))
  exact cons' (makeEdge_time h.fst' h.snd') (const [])

theorem entriesSubN_time : ComputableInPolyTime entriesSubN encForm (encList encTemplate) := by
  unfold entriesSubN
  apply flatMapWithInput (range.comp (grids_time (id' (encIn := encForm))))
  apply flatMapWithInput (range.comp (width_time (fst encForm encUnary)))
  apply flatMapWithInput (range.comp (width_time (fst (encProd encForm encUnary) encUnary).fst'))
  have h := id' (encIn := (encProd (encProd (encProd encForm encUnary) encUnary) encUnary))
  exact cons' (makeSubN_time h.fst'.fst'.fst' h.fst'.fst'.snd' h.fst'.snd' h.snd') (const [])

theorem entriesSubT_time : ComputableInPolyTime entriesSubT encForm (encList encTemplate) := by
  unfold entriesSubT
  apply flatMapWithInput (range.comp (grids_time (id' (encIn := encForm))))
  apply flatMapWithInput (range.comp (width_time (fst encForm encUnary)))
  apply flatMapWithInput (range.comp (width_time (fst (encProd encForm encUnary) encUnary).fst'))
  apply flatMapWithInput (range.comp (width_time (fst (encProd (encProd encForm encUnary) encUnary) encUnary).fst'.fst'))
  have h := id' (encIn := (encProd (encProd (encProd (encProd encForm encUnary) encUnary) encUnary) encUnary))
  exact cons' (makeSubT_time h.fst'.fst'.fst'.fst' h.fst'.fst'.fst'.snd' h.fst'.fst'.snd' h.fst'.snd' h.snd') (const [])

theorem entriesResN_time : ComputableInPolyTime entriesResN encForm (encList encTemplate) := by
  unfold entriesResN
  apply flatMapWithInput (range.comp (grids_time (id' (encIn := encForm))))
  apply flatMapWithInput (range.comp (width_time (fst encForm encUnary)))
  apply flatMapWithInput (range.comp (width_time (fst (encProd encForm encUnary) encUnary).fst'))
  have h := id' (encIn := (encProd (encProd (encProd encForm encUnary) encUnary) encUnary))
  exact cons' (makeResN_time h.fst'.fst'.fst' h.fst'.fst'.snd' h.fst'.snd' h.snd') (const [])

theorem entriesResT_time : ComputableInPolyTime entriesResT encForm (encList encTemplate) := by
  unfold entriesResT
  apply flatMapWithInput (range.comp (grids_time (id' (encIn := encForm))))
  apply flatMapWithInput (range.comp (width_time (fst encForm encUnary)))
  apply flatMapWithInput (range.comp (width_time (fst (encProd encForm encUnary) encUnary).fst'))
  apply flatMapWithInput (range.comp (width_time (fst (encProd (encProd encForm encUnary) encUnary) encUnary).fst'.fst'))
  have h := id' (encIn := (encProd (encProd (encProd (encProd encForm encUnary) encUnary) encUnary) encUnary))
  exact cons' (makeResT_time h.fst'.fst'.fst'.fst' h.fst'.fst'.fst'.snd' h.fst'.fst'.snd' h.fst'.snd' h.snd') (const [])

theorem entriesULo_time : ComputableInPolyTime entriesULo encForm (encList encTemplate) := by
  unfold entriesULo
  apply flatMapWithInput (range.comp (grids_time (id' (encIn := encForm))))
  have h := id' (encIn := (encProd encForm encUnary))
  exact cons' (makeULo_time h.fst' h.snd') (const [])

theorem entriesUHi_time : ComputableInPolyTime entriesUHi encForm (encList encTemplate) := by
  unfold entriesUHi
  apply flatMapWithInput (range.comp (grids_time (id' (encIn := encForm))))
  have h := id' (encIn := (encProd encForm encUnary))
  exact cons' (makeUHi_time h.fst' h.snd') (const [])

theorem entriesCLo_time : ComputableInPolyTime entriesCLo encForm (encList encTemplate) := by
  unfold entriesCLo
  apply flatMapWithInput (range.comp (grids_time (id' (encIn := encForm))))
  have h := id' (encIn := (encProd encForm encUnary))
  exact cons' (makeCLo_time h.fst' h.snd') (const [])

theorem entriesCHi_time : ComputableInPolyTime entriesCHi encForm (encList encTemplate) := by
  unfold entriesCHi
  apply flatMapWithInput (range.comp (grids_time (id' (encIn := encForm))))
  have h := id' (encIn := (encProd encForm encUnary))
  exact cons' (makeCHi_time h.fst' h.snd') (const [])

theorem entriesQc_time : ComputableInPolyTime entriesQc encForm (encList encTemplate) := by
  unfold entriesQc
  apply flatMapWithInput (range.comp (grids_time (id' (encIn := encForm))))
  have h := id' (encIn := (encProd encForm encUnary))
  exact cons' (makeQc_time h.fst' h.snd') (const [])

theorem entriesPsi_time : ComputableInPolyTime entriesPsi encForm (encList encTemplate) := by
  unfold entriesPsi
  apply flatMapWithInput (range.comp (grids_time (id' (encIn := encForm))))
  have h := id' (encIn := (encProd encForm encUnary))
  exact cons' (makePsi_time h.fst' h.snd') (const [])

theorem entriesOwn_time : ComputableInPolyTime entriesOwn encForm (encList encTemplate) := by
  unfold entriesOwn
  apply flatMapWithInput (range.comp (grids_time (id' (encIn := encForm))))
  have h := id' (encIn := (encProd encForm encUnary))
  exact cons' (makeOwn_time h.fst' h.snd') (const [])

theorem entriesBessel_time : ComputableInPolyTime entriesBessel encForm (encList encTemplate) := by
  unfold entriesBessel
  apply flatMapWithInput (range.comp (grids_time (id' (encIn := encForm))))
  have h := id' (encIn := (encProd encForm encUnary))
  exact cons' (makeBessel_time h.fst' h.snd') (const [])

theorem entriesTangent_time : ComputableInPolyTime entriesTangent encForm (encList encTemplate) := by
  unfold entriesTangent
  apply flatMapWithInput (range.comp (grids_time (id' (encIn := encForm))))
  apply flatMapWithInput (range.comp (grids_time (fst encForm encUnary)))
  apply flatMapWithInput (range.comp (count_time (fst (encProd encForm encUnary) encUnary).fst'))
  have h := id' (encIn := (encProd (encProd (encProd encForm encUnary) encUnary) encUnary))
  exact cons' (makeTangent_time h.fst'.fst'.fst' h.fst'.fst'.snd' h.fst'.snd' h.snd') (const [])

theorem entriesPsd_time : ComputableInPolyTime entriesPsd encForm (encList encTemplate) := by
  unfold entriesPsd
  apply flatMapWithInput (range.comp (bins_time (id' (encIn := encForm))))
  have h := id' (encIn := (encProd encForm encUnary))
  exact cons' (makePsd_time h.fst' h.snd') (const [])

theorem entriesKernel_time : ComputableInPolyTime entriesKernel encForm (encList encTemplate) := by
  unfold entriesKernel
  apply flatMapWithInput (range.comp (bins_time (id' (encIn := encForm))))
  apply flatMapWithInput (range.comp (width_time (fst encForm encUnary)))
  apply flatMapWithInput (range.comp (width_time (fst (encProd encForm encUnary) encUnary).fst'))
  have h := id' (encIn := (encProd (encProd (encProd encForm encUnary) encUnary) encUnary))
  exact cons' (makeKernel_time h.fst'.fst'.fst' h.fst'.fst'.snd' h.fst'.snd' h.snd') (const [])

theorem entriesScore_time : ComputableInPolyTime entriesScore encForm (encList encTemplate) := by
  unfold entriesScore
  apply flatMapWithInput (range.comp (bins_time (id' (encIn := encForm))))
  apply flatMapWithInput (range.comp (count_time (fst encForm encUnary)))
  have h := id' (encIn := (encProd (encProd encForm encUnary) encUnary))
  exact cons' (makeScore_time h.fst'.fst' h.fst'.snd' h.snd') (const [])

theorem entriesTarget_time : ComputableInPolyTime entriesTarget encForm (encList encTemplate) := by
  unfold entriesTarget
  exact cons' (makeTarget_time id') (const [])

theorem set0_time : ComputableInPolyTime set0 encForm (encList encTemplate) :=
  (listAppend' (listAppend' (listAppend' (listAppend' (listAppend' entriesNn_time entriesTri_time) entriesDiameter_time) entriesLower_time) entriesPrize_time) entriesEdge_time)

theorem set1_time : ComputableInPolyTime set1 encForm (encList encTemplate) :=
  (listAppend' (listAppend' (listAppend' entriesSubN_time entriesSubT_time) entriesResN_time) entriesResT_time)

theorem set2_time : ComputableInPolyTime set2 encForm (encList encTemplate) :=
  (listAppend' (listAppend' (listAppend' (listAppend' (listAppend' entriesULo_time entriesUHi_time) entriesCLo_time) entriesCHi_time) entriesQc_time) entriesPsi_time)

theorem set3_time : ComputableInPolyTime set3 encForm (encList encTemplate) :=
  (listAppend' (listAppend' entriesOwn_time entriesBessel_time) entriesTangent_time)

theorem set4_time : ComputableInPolyTime set4 encForm (encList encTemplate) :=
  (listAppend' (listAppend' (listAppend' entriesPsd_time entriesKernel_time) entriesScore_time) entriesTarget_time)

theorem templates_time : ComputableInPolyTime templates encForm (encList encTemplate) :=
  (listAppend' (listAppend' (listAppend' (listAppend' set0_time set1_time) set2_time) set3_time) set4_time)

theorem build_time : ComputableInPolyTime build encForm encDescription :=
  (ids_time id').prod templates_time

end ThinTrees.ExecTemplate
