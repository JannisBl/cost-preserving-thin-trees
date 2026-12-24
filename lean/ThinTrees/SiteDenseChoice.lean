module

public import ThinTrees.SiteDenseSearch
public import ThinTrees.SiteDenseRate
public import ThinTrees.SiteTest

@[expose] public section

/-! # The algorithmic refinement choice, Section 2.3

The input includes the two integers for the actual current rate.
The choice returns the set of sites, the new rate, and every min-cut
answer used. The rank inequalities apply to that particular set.
-/

namespace ThinTrees.Site
open Finset Closure CostLP DenseSearch

variable {n m t : ℕ} {P : Site n m} {p : Price} {q τ : ℝ}
    {U W : Finset (Fin (P.rank+1))}

structure Choice (P : Site n m) (q' : ℝ) (U W Y : Finset (Fin (P.rank+1))) : Prop where
  sub : Y ⊆ Wᶜ
  two : 2 ≤ Y.card
  proper : Y.card ≤ P.rank
  size : Y.card-1 ≤ 2*U.card
  shrink : 10*(Y.card-1) ≤ 7*P.rank
  density : q' * ((Y.card:ℝ) - 1) ≤ ((P.H.inside Y).card:ℝ)
  minimal : ∀ Z ⊂ Y, Z.Nonempty →
    ((P.H.inside Z).card:ℝ) ≤ q' * ((Z.card:ℝ) - 1)

theorem choice_of_minimal {q' : ℝ} {Y : Finset (Fin (P.rank+1))} (hy : Y ⊆ Wᶜ)
    (hm : MinimalDense P.H q' Y)
    (hs : Wᶜ.card-1 ≤ 2*U.card) (hr : 10*(Wᶜ.card-1) ≤ 7*P.rank) :
    P.Choice q' U W Y := by
  have := card_le_card hy
  have htwo := hm.1.1
  refine ⟨hy,htwo,by omega,by omega,by omega,hm.1.2,fun Z hz hz' => ?_⟩
  by_cases h : 2 ≤ Z.card
  · exact le_of_not_gt fun h' => hm.2 Z hz ⟨h,h'.le⟩
  have h1 : Z.card = 1 := by have := card_pos.mpr hz'; omega
  have h2 : P.H.inside Z = ∅ := by
    simpa using Graph.inside_small (S := univ) (H := P.H) (fun e _ => P.proper e) h1.le
  simp [h1,h2]

/-- A single run of exclusion tests, given any nonnegative rational
representation of the decremented rate. -/
theorem Test.choose_search (D : IntegerCut.Solver) (hs : P.Strength q) (ht : P.Test t τ U W)
    (hl : τ < q) (hu : q ≤ t) (hn : 0 ≤ τ) (hm : τ ≤ t/4)
    (hb : 0 < p.den) (he : (p.den:ℝ) * (q - splitLoss τ U.card) = p.num) :
    P.Choice (q - splitLoss τ U.card) U W (search D P.H p.num p.den Wᶜ).1 := by
  obtain ⟨ha,hr,hc,hd⟩ := test_density hs ht hl hu hn hm
  obtain ⟨hy,hmin⟩ := minimal D hb he (G := P.H) (S := Wᶜ) ⟨ha,hd⟩
  exact choice_of_minimal hy hmin hc hr

def chooseInner (D : IntegerCut.Solver) (P : Site n m) (p : Price) (t : ℕ)
    (U W : Finset (Fin (P.rank+1))) :=
  let r := DenseSearch.descend p t U.card
  (r,search D P.H r.num r.den Wᶜ)

theorem Test.choose_integer (D : IntegerCut.Solver) (hp : Tracks p n t P.rank q)
    (hs : P.Strength q) (ht : P.Test t (tau t) U W) (htp : 0 < t)
    (hlarge : 200 * (tau t:ℝ) ≤ t) :
    let z := chooseInner D P p t U W
    let Y := z.2.1
    let q' := q - splitLoss (tau t) U.card
    P.Choice q' U W Y ∧ Tracks z.1 n t (Y.card-1) q' ∧
      Tracks p n t (P.rank-(Y.card-1)) q ∧
      Measured D P.H z.1.num z.1.den (digits n t) Wᶜ := by
  have hlow := (reserve_lower (t := t) P.pos).trans hp.rate.lower
  have hl : (tau t:ℝ) < q := by linarith [show 0 < (t:ℝ) by positivity]
  have hm : (tau t:ℝ) ≤ t/4 := by linarith [Nat.cast_nonneg (α:=ℝ) (tau t)]
  have hu : U.card ≤ P.rank+1 := by simpa using card_le_univ U
  obtain ⟨h2,hsh,hc,_⟩ := test_density hs ht hl hp.rate.upper (by positivity) hm
  have hstart := hp.inner (show 0 < Wᶜ.card-1 by omega) ht.pos hu hc hsh hlarge
  have h := ht.choose_search D hs hl hp.rate.upper (by positivity) hm hstart.pos hstart.eq
  have := h.two
  have := h.proper
  dsimp only [chooseInner]
  exact ⟨h,hp.inner (by omega) ht.pos hu h.size h.shrink hlarge,
    hp.outer (by omega) (Nat.sub_le _ _),measured D P.H hstart.size.1 hstart.size.2 _⟩

end ThinTrees.Site
