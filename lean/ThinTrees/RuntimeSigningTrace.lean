module

public import ThinTrees.RuntimeSigningQuery
public import ThinTrees.Algorithms
public import ThinTrees.BinaryInput

@[expose] public section

/-! # Time for signing along the adaptive paths

`Procedures.extra` visits precisely the proposals inspected by the face
algorithm. A rejected repacking still incurs the cost of the signing that
preceded rejection. The signed objective calls the face routine twice. The
marginal controller repeats these calls for every objective in its trace.
These bounds apply to the signing stage alone, starting from the rational
description of each joint request.
-/

noncomputable section
namespace ThinTrees
open Turing.MultiTapeTM Discrepancy Discrepancy.SigningData Marginal FaceAlgorithm CostLP

namespace FaceAlgorithm.Procedures

variable {n m : ℕ} {G : Graph (n+1) m} {j : ℕ → ℕ}
  (U : Procedures G Refined.width j)

/-- Reserve a machine budget exactly when the picker produces a candidate. -/
def signingCost (e : ℕ) : ProposalCost G :=
  fun x hx t T => match U.picker x hx t T with
  | none => 0
  | some _ => (n+m+t+Refined.width (n+t)+2)^e

def signingBound (e N : ℕ) := (N+Refined.width N+2)^e

theorem signingBound_poly (e : ℕ) : Time.Poly (signingBound e) :=
  ((Time.Poly.id.add Refined.width_poly).add (.const 2)).pow e

theorem signingCost_le (e : ℕ) : (U.signingCost e).Bounded (signingBound e) := by
  intro x hx t T _ _
  unfold signingCost signingBound
  split
  · exact Nat.zero_le _
  have := Refined.width_poly.mono (show n+t ≤ n+m+t by omega)
  gcongr

end FaceAlgorithm.Procedures

namespace Discrepancy.PolySigning

variable (S : PolySigning) (R : OptimizationRoutines)

/-- All calls to the signing procedure in the four routines. The first
clause identifies the machine charged at each invocation, including the
precise bits used in repacking. The remaining clauses bound its cumulative
cost. The last one applies to any adaptive sequence produced by `traced`,
in particular the actual signed controller. -/
def CertifiedCalls : Prop :=
  ∃ (e d tapes : ℕ) (State : Type) (_ : Finite State) (M : Turing.MultiTapeTM tapes Bool State),
  ∀ {n m} (G : Graph (n+1) m) (x : QVector m) (hx : real x ∈ G.poly),
    let U := R.procedures S.matrixSigning G
    let W := U.signingCost e
    (∀ (t : ℕ) (T : Pack G (real x) t) (C : Candidate T Refined.width),
      U.picker x hx t T = some C →
      M.ComputesInTimeAndSpace
        (encRaw (raw Fintype.equivFin (Bundle.request C.control C.ht C.hb) C.b))
        (mask Fintype.equivFin (C.plus (U.tools x hx))) (W x hx t T) (W x hx t T)) ∧
    U.extra W hx ≤ ((BinaryInput.base G x).length+2)^d ∧
    (∀ (y p : QVector m) (η : ℚ), U.extra W hx ≤
      ((BinaryInput.prize G x y p η).length+⌈η⁻¹⌉₊+2)^d) ∧
    (∀ c, signedExtra U W R.cuts R.pricedLP x c ≤ ((BinaryInput.signed G x c).length+2)^d) ∧
    (∀ oracle : QVector m → Label m,
      let costs := (traced R.ellipsoid x oracle (limit R.ellipsoid x)).objectives
      (costs.map (signedExtra U W R.cuts R.pricedLP x)).sum ≤
        ((BinaryInput.base G x).length+2)^d)

theorem certifiedCalls : S.CertifiedCalls R := by
  obtain ⟨e,tapes,State,hfin,M,hM⟩ := S.chosenTime
  let p := Procedures.signingBound e
  have hp : Time.Poly p := Procedures.signingBound_poly e
  have hj : Time.Poly R.rankBudget := packingBudget_poly R.poly
  have htwo := (Time.Poly.const 2).mul (extraBound_poly hp)
  have hlimit : Time.Poly (fun N => (N+3)^R.ellipsoid.exponent) :=
    (Time.Poly.id.add (.const 3)).pow _
  obtain ⟨d,hd⟩ := (htwo.add (hlimit.mul htwo)).power_bound
  refine ⟨e,d,tapes,State,hfin,M,?_⟩
  intro n m G x hx U W
  let N := (BinaryInput.base G x).length
  have hn : n+1+m+Marginal.bits x+1 ≤ N := BinaryInput.base_bound hx
  have hnm : n+m ≤ N := by omega
  have hw : W.Bounded p := U.signingCost_le e
  have hf : U.extra W hx ≤ (N+2)^d := by
    refine (U.extra_bounded W Refined.width_poly hj hp hw hx hnm).trans ?_
    exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
      ((Nat.le_add_right _ _).trans (hd N))
  have hc := signedExtra_le U W R.cuts R.pricedLP hj hp hw x
  refine ⟨?_,hf,?_,?_,?_⟩
  · intro t T C hC
    dsimp only [W,Procedures.signingCost]
    rw [hC]
    exact hM Fintype.equivFin C.control C.ht C.hb C.hbt C.height
  · intro y p η
    refine hf.trans (Nat.pow_le_pow_left ?_ _)
    simp only [N,BinaryInput.prize,List.length_append]
    omega
  · intro c
    refine (hc c).trans (((Nat.le_add_right _ _).trans (hd (n+m))).trans
      (Nat.pow_le_pow_left ?_ _))
    have := BinaryInput.signed_bound hx c
    omega
  intro oracle costs
  obtain ⟨_,he,hl,_⟩ := traced_spec R.ellipsoid x oracle _ le_rfl
  have hlen : costs.length ≤ (N+3)^R.ellipsoid.exponent := by
    rw [← List.length_map (f := oracle), he]
    refine hl.trans ?_
    unfold limit budget
    exact Nat.pow_le_pow_left (by omega) _
  refine le_trans (List.sum_le_length_nsmul _ (2 * extraBound p (n+m)) ?_) ?_
  · intro y hy
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hy
    exact hc c
  rw [List.length_map,smul_eq_mul]
  exact (Nat.mul_le_mul hlen (htwo.mono hnm)).trans ((Nat.le_add_left _ _).trans (hd N))

end Discrepancy.PolySigning
end ThinTrees
