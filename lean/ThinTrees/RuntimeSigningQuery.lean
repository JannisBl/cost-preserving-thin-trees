module

public import ThinTrees.RuntimeSigningCoordinates
public import ThinTrees.SigningTimeBits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds

@[expose] public section

/-! # A uniform binary machine for every joint signing query

The machine starts with the rational factors and radicands of the
concatenated blocks. The length bound is in terms of the graph, packing
size and the height parameter of the auxiliary form. The machine receives
none of the real parameters in the correctness proof.
-/

noncomputable section
namespace ThinTrees
open Turing.MultiTapeTM Discrepancy Discrepancy.SigningData Frame.Elimination

namespace Discrepancy.SigningData

def rawBound (b s d k : ℕ) := 2*b + 1 + s * (2*(d*(2*(9*k+22)+1))+1)

theorem raw_length {E D : Type} [Fintype E] [Fintype D] (order : Numbering)
    (X : E → D → Frame.Expr) (b : ℕ) {k : ℕ} (hk : ∀ e i, (X e i).small k) :
    (encRaw (raw order X b)).length ≤ rawBound b (Fintype.card E) (Fintype.card D) k := by
  simp only [encRaw,raw,length_encProd,encUnary_apply,List.length_replicate,rawBound]
  refine Nat.add_le_add_left ?_ _
  refine (length_encList_le encRow _ (b := Fintype.card D*(2*(9*k+22)+1)) ?_).trans ?_
  · intro row hrow
    obtain ⟨e,rfl⟩ := List.mem_ofFn.mp hrow
    refine (length_encList_le encPair _ (b := 9*k+22) ?_).trans ?_
    · intro p hp
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
      obtain ⟨ha,hr⟩ := hk ((order E).symm e) ((order D).symm i)
      have := sized_length ha
      have := sized_length hr
      simp only [encPair,length_encProd]
      omega
    · rw [List.length_ofFn]
  · rw [List.length_ofFn]

def bound (N : ℕ) := rawBound N (N*N) (N+N*N) (Bundle.bound N)

theorem bound_poly : Time.Poly bound := by
  change Time.Poly (fun N => bound N)
  simp only [bound,rawBound]
  repeat' first | exact Time.Poly.id | exact Time.Poly.const _ | exact Bundle.bound_poly |
    apply Time.Poly.add | apply Time.Poly.mul

end Discrepancy.SigningData

namespace Bundle

variable {n m t b k : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  {Q : Bundle T b} {L : Matrix (Fin n) (Fin n) ℚ}

theorem request_small (h : Q.Controls (castM L)) (ht : 0 < t) (hb : 1 ≤ b)
    (hL : Form.Height k (castM L)) (e i) :
    (request h ht hb e i).small (inputBits n m t b k) := by
  have ha (e i) := first_small h ht hL e i
  have hu (e i) := Q.second_small hb e i
  exact simultaneous_small
    (k := Frame.coeffBits n (originalBits n m t k) + Frame.pivotBits n (originalBits n m t k) +
      Frame.representationBits (m*t) (m*t) b)
    (A := first h ht) (B := Q.second hb)
    (fun e i => ⟨(ha e i).1.mono (Nat.le_add_right _ _),(ha e i).2.mono (Nat.le_add_right _ _)⟩)
    (fun e i => ⟨(hu e i).1.mono (Nat.le_add_left _ _),(hu e i).2.mono (Nat.le_add_left _ _)⟩)
    e i

theorem request_length (order : Numbering)
    (h : Q.Controls (castM L)) (ht : 0 < t) (hb : 1 ≤ b) (hbt : b ≤ t)
    (hL : Form.Height k (castM L)) :
    (encRaw (raw order (request h ht hb) b)).length ≤ SigningData.bound (n+m+t+k) := by
  let N := n+m+t+k
  have hn : n ≤ N := by unfold N; omega
  have hm : m ≤ N := by unfold N; omega
  have ht' : t ≤ N := by unfold N; omega
  have hb' : b ≤ N := hbt.trans ht'
  have hk : k ≤ N := by unfold N; omega
  have hbit := bit_bound hn hm ht' hb' hk
  have hsize : inputBits n m t b k ≤ Bundle.bound N := by
    simp only [bitBound] at hbit
    omega
  have hs : Fintype.card Q.Edge ≤ N*N := Q.edge_count.trans (Nat.mul_le_mul hm ht')
  have hd : Fintype.card (Fin n ⊕ Q.Coord) ≤ N+N*N := by
    rw [Fintype.card_sum,Fintype.card_fin]
    exact Nat.add_le_add hn ((Q.coord_count hb).trans (Nat.mul_le_mul hm ht'))
  refine (raw_length order _ b (request_small h ht hb hL)).trans ?_
  change rawBound _ _ _ _ ≤ rawBound N (N*N) (N+N*N) (Bundle.bound N)
  unfold rawBound
  gcongr

end Bundle

namespace Discrepancy.PolySigning

variable (S : PolySigning)

def signRaw (x : Raw) : List Bool := S.signVectors (SigningData.approximate x)

theorem signRawTime : ComputableInPolyTime S.signRaw encRaw encBits :=
  S.vectorTime.comp approximateTime

theorem chosen_eq (order : Numbering)
    {n m t b : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
    {Q : Bundle T b} {L : Matrix (Fin n) (Fin n) ℚ}
    (h : Q.Controls (castM L)) (ht : 0 < t) (hb : 1 ≤ b) :
    S.signRaw (raw order (Bundle.request h ht hb) b) =
      mask order (Bundle.chosen h ht hb ((S.matrixSigningAt order).signer _ _)) := by
  rw [signRaw, SigningData.approximate_eq]
  exact S.vectorSigns order _

/-- The same machine and exponent work for all numberings, dimensions
and proposals, including the ones on which repacking later stops. -/
theorem chosenTime :
    ∃ (e tapes : ℕ) (State : Type) (_ : Finite State) (M : Turing.MultiTapeTM tapes Bool State),
    ∀ (order : Numbering) {n m t b k : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
      {Q : Bundle T b} {L : Matrix (Fin n) (Fin n) ℚ}
      (h : Q.Controls (castM L)) (ht : 0 < t) (hb : 1 ≤ b),
      b ≤ t → Form.Height k (castM L) →
      M.ComputesInTimeAndSpace (encRaw (raw order (Bundle.request h ht hb) b))
        (mask order (Bundle.chosen h ht hb ((S.matrixSigningAt order).signer _ _)))
        ((n+m+t+k+2)^e) ((n+m+t+k+2)^e) := by
  obtain ⟨c,d,tapes,State,hs,M,hM⟩ := computableInPolyTime_exists_timeAndSpace S.signRawTime
  obtain ⟨e,he⟩ := ((Time.Poly.const c).mul
    ((SigningData.bound_poly.add (Time.Poly.const 1)).pow d)).power_bound
  refine ⟨e,tapes,State,hs,M,?_⟩
  intro order n m t b k G x T Q L h ht hb hbt hL
  have hl := Bundle.request_length order h ht hb hbt hL
  have hh := Nat.le_trans (Nat.mul_le_mul_left c
    (Nat.pow_le_pow_left (Nat.add_le_add_right hl 1) d)) (he (n+m+t+k))
  rw [← S.chosen_eq]
  obtain ⟨hout,htime,hspace⟩ := hM (raw order (Bundle.request h ht hb) b)
  exact ⟨hout,htime.mono hh,hspace.mono hh⟩

end Discrepancy.PolySigning
end ThinTrees
