module

public import ThinTrees.ExecCompiled

@[expose] public section

/-! # Lemma 3.6 on the binary input to a partial assignment

The accuracy requested for the optimum is an ordinary binary rational.
The extra unary input bounds only the reciprocal of the program's ε.
Neither the grid nor a separation oracle is supplied by the caller. -/

namespace ThinTrees.Runtime.ExecPrize
open Marginal PrizeAlgorithm Turing.MultiTapeTM ComputableInPolyTime
open PrizeWalk (token)
open PrizeRows (normalized)
open RuntimeThreshold (estimate estimate_time realize realize_time restrict encTemplate)

abbrev Task := Input × Decision.Masks × ℚ
abbrev encTask := encProd encInput (encProd Decision.encMasks encRat)

variable (M : DenseLP.Machine)

def opt (x : Task) :=
  let a := (scores ExecTemplate.build x.1).2
  let u := x.2.1.1
  let s := x.2.1.2
  let c := a.2.2.2
  estimate M (a.1.2.map (realize u s)) a.2.1 a.2.2.1 (restrict a.1.1 u)
    c.1 c.2.1 c.2.2 (min x.2.2 (1/2))

theorem opt_time : ComputableInPolyTime (opt M) encTask encRat := by
  have hx := id' (encIn := encTask)
  have hu := hx.snd'.fst'.fst'
  have hs := hx.snd'.fst'.snd'
  have ha := ((scores_time _ ExecTemplate.build_time).comp hx.fst').snd'
  have hc := ha.snd'.snd'.snd'
  have hp := fst encTask encTemplate
  have ht := mapWithInput (f := fun i => realize i.2.1.1 i.2.1.2) ha.fst'.snd'
    (realize_time (hu.comp hp) (hs.comp hp) (snd _ _))
  have hw := mapWithInput (f := fun i j => i.2.1.1.getD j false) ha.fst'.fst'
    (bitsGetDWithInput (hu.comp (fst _ _)) (snd _ _) false)
  have hv : ComputableInPolyTime (fun x : Task => min x.2.2 (1/2)) encTask encRat := by
    simp only [min_def]
    exact ite_decide (rat_le' hx.snd'.snd' (const (1/2))) hx.snd'.snd' (const (1/2))
  exact estimate_time M ht ha.snd'.fst' ha.snd'.snd'.fst'
    ((bits_encList_polyTime encBool).2.comp hw) hc.fst' hc.snd'.fst' hc.snd'.snd' hv

variable {m b n : ℕ} {O : Label m} {l : List (Ends m)} {p : QVector m} {ε ν : ℚ}

theorem opt_correct (hi : Inputs b O l p ε) (hn : ε⁻¹ ≤ (n:ℚ)) (U S : Label m)
    (hv : 0 < ν) :
    |(opt M ((b,maskOf O,l.map token,List.ofFn p,ε,n),(maskOf U,maskOf S),ν) : ℝ) -
      (model hi).value (Midpoint.signs O S) (Midpoint.free O U)| ≤ ν := by
  let P := model hi
  let z := data b O l p ε
  let w := normalized O p
  have he : 0 < ε := by exact_mod_cast hi.2.2.2.2.1
  have hg : z.2.2.1.length = Fintype.card ↥(Presentation.rows w ε) :=
    ExecGrid.rows_length O p ε _ he (Nat.le_ceil _)
  have hd : z.2.2.2.1.length = Fintype.card ↥(Presentation.bins w ε) :=
    Halving.bins_length O p ε
  let a := PrizePath.objective b (maskOf O) (l.map token) ε
  let r := PrizeBins.radius z.1.2 ε
  have ha : (a:ℝ) = P.M := by
    unfold a
    rw [PrizePath.objective_eq hi.2.2.1]
    exact Presentation.objective_eq (ord hi) (pos hi) hi.2.2.2.2.1 b
  have hr : (r:ℝ) = P.radius := by
    change (PrizeBins.radius (PrizeRows.active (maskOf O,List.ofFn p)) ε:ℝ) = _
    rw [PrizeRows.active_eq]
    change (PrizeBins.radius (List.ofFn (w ∘ PrizeRows.labelOrder O)) ε:ℝ) = _
    rw [PrizeBins.radius_eq]
    exact Presentation.radius_eq (ord hi) (pos hi) hi.2.2.2.2.1 b
  have ht := compiles M hi
  have hdata := Halving.program_data P (setup hi) (fun _ => rfl) (fun _ => rfl)
  have hrat := rational hi
  have hgls := ht.gls hdata (Halving.coeffs P hrat) (ε := ε) rfl U S
  obtain ⟨a',r',ha',hr',hc⟩ := (hdata S).opt ((libraryOracles m).entropy_min O) hgls
    hrat.2.2.1 hrat.2.2.2.2 hrat.1 ν hv
  have ea : a' = a := Rat.cast_injective (α := ℝ) (ha'.trans ha.symm)
  have er : r' = r := Rat.cast_injective (α := ℝ) (hr'.trans hr.symm)
  subst a' r'
  have h1 : 1 ≤ a := by exact_mod_cast (Midpoint.Program.one_le_M.trans ha.ge : (1:ℝ) ≤ a)
  have hν : 0 < min ν (1/2) := by positivity
  simp only [opt,scores,form_eq hn]
  let t := ExecTemplate.build z
  change |(estimate M (t.2.map (realize (maskOf U) (maskOf S))) z.2.2.1.length
    z.2.2.2.1.length (restrict t.1 (maskOf U)) ε a r (min ν (1/2)):ℝ) - _| ≤ _
  rw [hg,hd,estimate,RuntimeThreshold.upper,ite_eq_left h1,RuntimeThreshold.accuracy,ite_eq_left hν]
  exact hc

end ThinTrees.Runtime.ExecPrize
