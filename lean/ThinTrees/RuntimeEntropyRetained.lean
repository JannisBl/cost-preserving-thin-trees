module

public import ThinTrees.RuntimeEntropyFamily
public import ThinTrees.RuntimeEntropyDynamic

@[expose] public section

/-! # The terminal solve and retained set for the halving rule

The preprocessed description does not depend on the sign decision.
From the sign mask instantiate the grounded SDP, solve at tolerance
ε²/4 and retain exactly those selected edges with deletion below ε.
-/

namespace ThinTrees.RuntimeRetained
open Midpoint Midpoint.SDP Midpoint.SDP.Ellipsoid
open Marginal RuntimeTerminal
open Turing.MultiTapeTM ComputableInPolyTime
open RuntimeEllipsoid (vector encVec)
open ThinTrees.Runtime (maskOf mask_lookup)

variable (M : DenseLP.Machine)

def finish (idx : List ℕ) (x : List ℚ) (s : List Bool) (ε : ℚ) :=
  (List.range idx.length).map fun i =>
    s.getD i false && decide (x.getD (idx.getD i 0) 0 < ε)

def retain (p : Description) (s : List Bool) (ε : ℚ) :=
  finish p.2.2.2.2.2 (compute M (params p s (ε^2/4))) s ε

section Time
variable {X : Type} {enc : X ↪ List Bool} {p : X → Description} {s : X → List Bool}
  {ε : X → ℚ} {idx : X → List ℕ} {x : X → List ℚ}

theorem finish_time (hi : ComputableInPolyTime idx enc (encList encUnary))
    (hx : ComputableInPolyTime x enc encVec) (hs : ComputableInPolyTime s enc encBits)
    (he : ComputableInPolyTime ε enc encRat) :
    ComputableInPolyTime (fun i => finish (idx i) (x i) (s i) (ε i)) enc encBits := by
  have hp := fst enc encUnary
  have hq := snd enc encUnary
  have hu := listGetDWithInput (hi.comp hp) hq 0
  unfold finish
  refine (bits_encList_polyTime encBool).2.comp ?_
  apply listTabulate (length_list' hi)
  exact bool_and' (bitsGetDWithInput (hs.comp hp) hq false)
    (rat_lt' (listGetDWithInput (hx.comp hp) hu 0) (he.comp hp))

theorem retain_time (hp : ComputableInPolyTime p enc encDescription)
    (hs : ComputableInPolyTime s enc encBits) (he : ComputableInPolyTime ε enc encRat) :
    ComputableInPolyTime (fun i => retain M (p i) (s i) (ε i)) enc encBits := by
  have hr := params_time hs hp (rat_div' (rat_pow' he (const 2)) (const 4))
  exact finish_time hp.snd'.snd'.snd'.snd'.snd'
    ((Runtime.runs_iff.mp (compute_time M)).comp hr) hs he

abbrev encDecision := encProd encDescription (encProd encBits encRat)

def decision (p : Description × List Bool × ℚ) := retain M p.1 p.2.1 p.2.2

theorem decision_time : ComputableInPolyTime (decision M) encDecision encBits := by
  have h := id' (encIn := encDecision)
  exact retain_time M h.fst' h.snd'.fst' h.snd'.snd'

end Time

noncomputable section
variable {n : ℕ} {O : Label n} {G D : Type} (R : Program (V O) ↥O G D) (g : V O)

def description (c : ℚ) := data (Fintype.equivFin (Coord O)).symm (Fintype.equivFin (V O)) R g c

theorem read_result (e : Fin (Fintype.card (Coord O)) ≃ Coord O)
    (y : RationalVariables (V O) ↥O) (i : Fin n) :
    (result e y).getD (address e i) 0 = if h : i ∈ O then y.d ⟨i,h⟩ else 0 := by
  by_cases h : i ∈ O
  · simp only [result,vector,address,dite_eq_left h,Runtime.lookup,Equiv.apply_symm_apply,Sum.elim_inl]
  · have hlen : (result e y).length = Fintype.card (Coord O) := List.length_ofFn
    rw [address,dite_eq_right h,dite_eq_right h,List.getD_eq_getElem?_getD,List.getElem?_eq_none hlen.le]
    rfl

theorem finish_eq (e : Fin (Fintype.card (Coord O)) ≃ Coord O)
    (y : RationalVariables (V O) ↥O) (s : Label n) (ε : ℚ) :
    finish (List.ofFn (address e)) (result e y) (maskOf s) ε =
      maskOf (MoveSearch.keep s (fun i => if hi : i ∈ O then y.d ⟨i,hi⟩ else 0) ε) := by
  simp only [finish,List.length_ofFn,Runtime.tabulate_eq,Runtime.lookup,mask_lookup,read_result]
  refine congrArg List.ofFn (funext fun i => Bool.eq_iff_iff.mpr ?_)
  simp only [Bool.and_eq_true,decide_eq_true_eq,MoveSearch.keep,Finset.mem_filter]

theorem retain_eq {c ε : ℚ} (hc : (c : ℝ) = R.C) (hε : (ε : ℝ) = R.ε)
    (hg : ground? R = some g) (s : Label n) :
    retain M (description R g c) (maskOf s) ε =
      maskOf (MoveSearch.retained ((PrizeAlgorithm.libraryOracles n).solve R) ε s) := by
  let e := (Fintype.equivFin (Coord O)).symm
  let u := Fintype.equivFin (V O)
  rw [retain,description,params_eq e u R g hc hε,reference M e u R _ g hc hε _ hg]
  exact finish_eq e _ s ε

end
end ThinTrees.RuntimeRetained
