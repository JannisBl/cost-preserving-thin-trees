module

public import ThinTrees.RuntimeMoves
public import ThinTrees.RuntimeEntropyDynamic
public import ThinTrees.RuntimePrizeSearch

@[expose] public section

/-! # The rational score for a halving decision

One table is reused by the two children and by every subsequent
decision. The table includes the order of the active labels. -/

namespace ThinTrees.Runtime.Decision
open Marginal Midpoint PrizeAlgorithm MoveSearch
open RuntimeThreshold (Description encDescription dynamic dynamic_time description)
open Turing.MultiTapeTM ComputableInPolyTime DenseLP.Binary

abbrev MatrixData := Description × ℕ × ℕ × ℚ × ℚ × ℚ
abbrev encMatrix := encProd encDescription (encProd encUnary
  (encProd encUnary (encProd encRat (encProd encRat encRat))))
abbrev Scores := (List ℚ × List Bool) × MatrixData
abbrev encScores := encProd (encProd encVec encBits) encMatrix
abbrev Masks := List Bool × List Bool
abbrev encMasks := encProd encBits encBits

variable (P : DenseLP.Machine)

def value (p : List ℚ) (s : List Bool) := (Blocks.filterVec s p).sum

def score (a : Scores) (s : Masks) :=
  let d := a.2
  let c := d.2.2.2
  let p := a.1.1
  c.1 * (value p s.2 + value p s.1 / 2) - value p a.1.2 *
    dynamic P d.1 d.2.1 d.2.2.1 s.1 s.2 c.1 c.2.1 c.2.2

theorem value_time {X : Type} {enc : X ↪ List Bool} {p : X → List ℚ} {s : X → List Bool}
    (hp : ComputableInPolyTime p enc encVec) (hs : ComputableInPolyTime s enc encBits) :
    ComputableInPolyTime (fun i => value (p i) (s i)) enc encRat :=
  rat_sum.comp (Blocks.filter_time hs hp)

theorem score_time : ComputableInPolyTime (fun p : Scores × Masks => score P p.1 p.2)
    (encProd encScores encMasks) encRat := by
  have ha := fst encScores encMasks
  have hs := snd encScores encMasks
  have hd := ha.snd'
  have hc := hd.snd'.snd'.snd'
  have hp := ha.fst'.fst'
  have he := dynamic_time P hs.fst' hs.snd' hd.fst' hd.snd'.fst' hd.snd'.snd'.fst'
    hc.fst' hc.snd'.fst' hc.snd'.snd'
  exact rat_sub' (rat_mul' hc.fst' (rat_add' (value_time hp hs.snd')
    (rat_div' (value_time hp hs.fst') (const 2)))) (rat_mul' (value_time hp ha.fst'.snd') he)

variable {m : ℕ} {O : Label m} {F D : Type} [Fintype F] [Fintype D]

lemma value_eq (p : QVector m) (S : Label m) :
    value (List.ofFn p) (maskOf S) = ∑ i ∈ S, p i := by
  simp only [value,Blocks.filter_eq,List.sum_ofFn,CostLP.restrict]
  rw [← Finset.sum_filter]
  simp

noncomputable def data (A : Program (↥O × Bool) ↥O F D) (ε b r : ℚ) : MatrixData :=
  (description A,Fintype.card F,Fintype.card D,ε,b,r)

def Good (d : Scores) (est : Estimate m) : Prop :=
  ∀ U R : Label m, score P d (maskOf U,maskOf R) = est U R

theorem exact_scores (A : Program (↥O × Bool) ↥O F D) {ε b : ℚ} (r : ℚ) (p : QVector m)
    (hd : ∀ R, A.Data (signs O R)) (hc : Threshold.Coeffs A) (he : (ε:ℝ) = A.ε)
    (hb : A.M ≤ (b:ℝ)) (ho : O.Nonempty) :
    Good P ((List.ofFn p,maskOf O),data A ε b r)
      (estimated p ε O (estimate ((libraryOracles m).tests A) b r ε O)) := by
  intro U R
  simp only [score,data,value_eq,estimated,RuntimeThreshold.dynamic_eq P A U R (hd R) hc he hb ho r]

end ThinTrees.Runtime.Decision
