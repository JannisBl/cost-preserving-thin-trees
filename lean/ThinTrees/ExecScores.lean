module

public import ThinTrees.ExecHalf

@[expose] public section

/-! # Encoding the objective comparisons

Generate both dimensions from the lengths of the row lists. The score
identity holds for every pair of masks, including intermediate trials
that never occur on an accepting run. -/

namespace ThinTrees.Runtime.ExecPrize
open Marginal PrizeAlgorithm Turing.MultiTapeTM ComputableInPolyTime
open PrizeWalk (token)
open PrizeRows (normalized)
open MoveSearch (estimated estimate)

variable (build : Halving.Form → RuntimeThreshold.Description)

def scores (x : Input) : Decision.Scores :=
  let z := form x
  let ε := z.2.2.2.2.1
  ((x.2.2.2.1,x.2.1),build z,z.2.2.1.length,z.2.2.2.1.length,ε,
    PrizePath.objective x.1 x.2.1 x.2.2.1 ε,PrizeBins.radius z.1.2 ε)

theorem scores_time (ht : ComputableInPolyTime build Halving.encForm RuntimeThreshold.encDescription) :
    ComputableInPolyTime (scores build) encInput Decision.encScores := by
  have hx := id' (encIn := encInput)
  have hy := form_time
  have ha := ht.comp hy
  have hg := hy.snd'.snd'.fst'.length_list'
  have hd := hy.snd'.snd'.snd'.fst'.length_list'
  have he := hy.snd'.snd'.snd'.snd'.fst'
  have hm := PrizePath.objective_time hx.fst' hx.snd'.fst' hx.snd'.snd'.fst' he
  have hr := PrizeBins.radius_time hy.fst'.snd' he
  have h := (hx.snd'.snd'.snd'.fst'.prod hx.snd'.fst').prod
    (ha.prod (hg.prod (hd.prod (he.prod (hm.prod hr)))))
  unfold scores
  simpa only [Function.comp_def,id_eq] using h

variable {m b n : ℕ} {O : Label m} {l : List (Ends m)} {p : QVector m} {ε : ℚ}

theorem scores_good (M : DenseLP.Machine) (ht : Compiles M build) (hi : Inputs b O l p ε)
    (hn : ε⁻¹ ≤ (n:ℚ)) :
    let c := cfg M build hi
    Decision.Good M (scores build (b,maskOf O,l.map token,List.ofFn p,ε,n))
      (estimated p ε O (estimate c.tests c.M c.r ε O)) := by
  intro c
  let w := normalized O p
  let z := data b O l p ε
  have he : 0 < ε := by exact_mod_cast hi.2.2.2.2.1
  have hg : z.2.2.1.length = Fintype.card ↥(Presentation.rows w ε) :=
    ExecGrid.rows_length O p ε _ he (Nat.le_ceil _)
  have hd : z.2.2.2.1.length = Fintype.card ↥(Presentation.bins w ε) :=
    Halving.bins_length O p ε
  have hr : PrizeBins.radius z.1.2 ε = c.r := by
    change PrizeBins.radius (PrizeRows.active (maskOf O,List.ofFn p)) ε = _
    rw [PrizeRows.active_eq]
    exact PrizeBins.radius_eq w (PrizeRows.labelOrder O) ε
  have hm : PrizePath.objective b (maskOf O) (l.map token) ε = c.M :=
    PrizePath.objective_eq hi.2.2.1 b ε
  have hM : (c.M:ℝ) = (model hi).M :=
    Presentation.objective_eq (ord hi) (pos hi) hi.2.2.2.2.1 b
  have hsc : scores build (b,maskOf O,l.map token,List.ofFn p,ε,n) =
      ((List.ofFn p,maskOf O),build z,Fintype.card ↥(Presentation.rows w ε),
        Fintype.card ↥(Presentation.bins w ε),ε,c.M,c.r) := by
    rw [← hg,← hd,← hr,← hm]
    simp only [scores,form_eq hn]
    rfl
  rw [hsc]
  exact (ht hi).scores c.r p (ε := ε) rfl hM.ge hi.2.1

end ThinTrees.Runtime.ExecPrize
