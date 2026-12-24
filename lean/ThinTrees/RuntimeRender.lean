module

public import ThinTrees.RuntimePresentation

@[expose] public section

/-! # Interface between the explicit program and the solver charts

The missing operation expands local constraints into coefficient
arrays in the solvers' numbering. Array dimensions, objective bound
and radius are computed here. -/

namespace ThinTrees.Runtime.Halving
open Marginal PrizeAlgorithm Turing.MultiTapeTM ComputableInPolyTime
open PrizeWalk (token)

abbrev Arrays := RuntimeThreshold.Description × RuntimeRetained.Description
abbrev encArrays := encProd RuntimeThreshold.encDescription RuntimeRetained.encDescription
abbrev Render := Form → Arrays

def FastRender (r : Render) : Prop := RunsInPolyTime encForm encArrays r

def place (a : Arrays) (ng nd : ℕ) (ε M r : ℚ) : Tables :=
  ((a.1,ng,nd,ε,M,r),a.2)

def render (r : Render) (x : Input) : Tables :=
  let z := form x
  let ε := z.2.2.2.2.1
  place (r z) z.2.2.1.length z.2.2.2.1.length ε
    (PrizePath.objective x.1 x.2.1 x.2.2.1 ε) (PrizeBins.radius z.1.2 ε)

theorem render_time {r : Render} (ht : FastRender r) : Fast (render r) := by
  have hx := id' (encIn := encInput)
  have hy := form_time
  have ha := (runs_iff.mp ht).comp hy
  have hg := hy.snd'.snd'.fst'.length_list'
  have hd := hy.snd'.snd'.snd'.fst'.length_list'
  have he := hy.snd'.snd'.snd'.snd'.fst'
  have hm := PrizePath.objective_time hx.fst' hx.snd'.fst' hx.snd'.snd'.fst' he
  have hr := PrizeBins.radius_time hy.fst'.snd' he
  have h := (ha.fst'.prod (hg.prod (hd.prod (he.prod (hm.prod hr))))).prod ha.snd'
  apply runs_iff.mpr
  unfold render place
  simpa only [Function.comp_def,id_eq] using h

def Matches (r : Render) : Prop :=
  ∀ {m : ℕ} (b : ℕ) (O : Label m) (l : List (Ends m)) (p : QVector m) (j : ℕ)
    (hi : Inputs b O l p (accuracy (1/2) j)),
    let w := PrizeRows.normalized O p
    let ε := accuracy (1/2) j
    let cfg := (prepareData (libraryOracles m) hi).val
    let y := r (form (b,maskOf O,l.map token,List.ofFn p,j))
    Describes O ε cfg (place y (Fintype.card ↥(Presentation.rows w ε))
      (Fintype.card ↥(Presentation.bins w ε)) ε cfg.M cfg.r)

theorem render_eq {r : Render} (h : Matches r) : Constructs (render r) := by
  intro m b O l p j hi
  let ε := accuracy (1/2) j
  let z := form (b,maskOf O,l.map token,List.ofFn p,j)
  have hg : z.2.2.1.length =
      Fintype.card ↥(Presentation.rows (PrizeRows.normalized O p) ε) := rows_length O p j
  have hd : z.2.2.2.1.length =
      Fintype.card ↥(Presentation.bins (PrizeRows.normalized O p) ε) := bins_length O p ε
  have hr : PrizeBins.radius z.1.2 ε = Presentation.radiusQ (PrizeRows.normalized O p) ε := by
    change PrizeBins.radius (PrizeRows.active (maskOf O,List.ofFn p)) ε = _
    rw [PrizeRows.active_eq]
    exact PrizeBins.radius_eq (PrizeRows.normalized O p) (PrizeRows.labelOrder O) ε
  let cfg := (prepareData (libraryOracles m) hi).val
  have eqM : PrizePath.objective b (maskOf O) (l.map token) ε = cfg.M :=
    PrizePath.objective_eq hi.2.2.1 b _
  have eqR : PrizeBins.radius z.1.2 ε = cfg.r := hr
  have heq : render r (b,maskOf O,l.map token,List.ofFn p,j) =
      place (r z) (Fintype.card ↥(Presentation.rows (PrizeRows.normalized O p) ε))
        (Fintype.card ↥(Presentation.bins (PrizeRows.normalized O p) ε)) ε cfg.M cfg.r := by
    rw [← hg,← hd,← eqM,← eqR]
    rfl
  rw [heq]
  exact h b O l p j hi

end ThinTrees.Runtime.Halving
