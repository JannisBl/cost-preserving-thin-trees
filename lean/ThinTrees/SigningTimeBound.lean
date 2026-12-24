module

public import ThinTrees.SigningTimeRepack
public import ThinTrees.TimePoly

@[expose] public section

/-! # Cost of the rational discrepancy query and the packing subroutines

The bounds below include direct partition calls or the complete tree-copy assignment loop. Each
minimization is over the original edge set of a quotient. For each of its
value queries the independent-set tests are counted separately.
-/

noncomputable section
namespace ThinTrees

open Finset MoveSearch Time

namespace PackingAlgorithm
open UnionRank

variable {n m b R C q : ℕ} (o : Optimizer m R C q) (G : Graph (n+1) m)

/-- Number of integer minimizations on the executed transfer path.
At each nonempty batch we form the list of all possible receiving trees. -/
def transferCalls : ℕ → Family m b → (Fin m → ℕ) → ℕ
  | 0, _, _ => 0
  | k+1, U, c =>
    if h : (remaining c).Nonempty then
      let e := (remaining c).min' h
      if hi : (choices o G U c e).Nonempty then
        let i := (choices o G U c e).min' hi
        b + transferCalls k (push U i e) (takeOne c e)
      else b
    else 0

theorem transferCalls_le (k : ℕ) (U : Family m b) (c : Fin m → ℕ) :
    transferCalls o G k U c ≤ k*b := by
  induction k generalizing U c with
  | zero => simp [transferCalls]
  | succ k ih =>
    rw [transferCalls,Nat.succ_mul,add_comm]
    split
    · dsimp only
      split
      · exact Nat.add_le_add_left (ih _ _) _
      exact Nat.le_add_right _ _
    exact Nat.zero_le _

def minimizations (b : ℕ) (c : Fin m → ℕ) :=
  match o.partition with
  | some _ => min 1 ((∑ i, c i)*b)
  | none => if b = 0 then 0 else transferCalls o G (∑ i, c i) (empty m b) c

lemma minimizations_le (b : ℕ) (c : Fin m → ℕ) :
    minimizations o G b c ≤ (∑ i, c i)*b := by
  unfold minimizations
  cases o.partition with
  | some _ => exact min_le_right _ _
  | none =>
    change (if b = 0 then 0 else transferCalls o G (∑ i, c i) (empty m b) c) ≤ _
    split
    · exact Nat.zero_le _
    exact transferCalls_le _ _ _ _ _

end PackingAlgorithm

namespace Bundle
open ThinTrees.Frame Discrepancy PackingAlgorithm

variable {n m b t q r : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  (Q : Bundle T b)

def determinantCount :=
  ∑ i, (batches (Q.H i) b (fuel (Q.ne i) b) 1).length * (Q.ne i + 1)

lemma determinantCount_le :
    Q.determinantCount ≤ 8*b^4*(m*t)*(m*t+1) := by
  refine (sum_le_sum fun i _ => (frame_cost (Q.H i) b).1).trans ?_
  refine le_trans (sum_le_sum (g := fun i => 8*b^4*Q.ne i*(m*t+1)) ?_) ?_
  · intro i _
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Q.quotient_le i) 1)
  rw [← sum_mul,← mul_sum]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ Q.total_quotient)

def minimizerCount (o : Q.Solvers q) (plus : Finset Q.Edge) (r : ℕ) :=
  (t/2+1)*Q.q + ∑ i, minimizations (o i) (Q.H i) r (Q.capacity plus i)

lemma minimizerCount_le (o : Q.Solvers q) (plus : Finset Q.Edge) (hr : r ≤ t) :
    Q.minimizerCount o plus r ≤ (t+1)*Q.q + m*t*t := by
  apply add_le_add
  · exact Nat.mul_le_mul_right _ (by omega)
  refine le_trans (sum_le_sum (fun i _ => minimizations_le (o i) (Q.H i) r (Q.capacity plus i))) ?_
  rw [← sum_mul]
  apply Nat.mul_le_mul _ hr
  refine le_trans (sum_le_sum (g := Q.ne) ?_) Q.total_quotient
  intro i _
  refine le_trans (sum_le_sum (fun e _ => Q.unit_cap plus i e)) ?_
  simp

/-- Count one EJ query, the determinants in frame rescaling, the n plus
sum(nᵢ) principal solves, all midpoint comparisons in the simultaneous
rationalization, and all entries of its rank-one matrices. -/
def matrixCount :=
  let s := Fintype.card Q.Edge
  let d := Fintype.card (Fin n ⊕ Q.Coord)
  1 + Q.determinantCount + d + s*d*(digits b s d+1) + s*d*d

def matrixBound (n m t b : ℕ) :=
  let s := m*t
  let d := n+m*t
  1 + 8*b^4*s*(s+1) + d + s*d*(precision n m t b + 1) + s*d*d

lemma matrixCount_le (hb : 1 ≤ b) : Q.matrixCount ≤ matrixBound n m t b := by
  have hs := Q.edge_count
  have hd : Fintype.card (Fin n ⊕ Q.Coord) ≤ n+m*t := by
    simpa using Nat.add_le_add_left (Q.coord_count hb) n
  have hu : digits b (Fintype.card Q.Edge) (Fintype.card (Fin n ⊕ Q.Coord)) ≤
      precision n m t b := by
    refine (digits_le _ _ _).trans ?_
    unfold precision
    gcongr
  have := Q.determinantCount_le
  unfold matrixCount matrixBound
  dsimp only
  gcongr

def operations (o : Q.Solvers q) (A : Finset Q.Edge) (r : ℕ) (test : Subsets m → Bool) :=
  Q.matrixCount + Q.minimizerCount o A r + (Q.scanCost o A + Q.buildCost o A r) +
  ∑ j, (Q.assemble o A r j).cost test

def opBound (n m t b d q : ℕ) :=
  matrixBound n m t b + ((t+1)*d + m*t*t) + graphicBound m t q + t*m

theorem operations_le (o : Q.Solvers q) (A : Finset Q.Edge) (test : Subsets m → Bool)
    (hb : 1 ≤ b) (hr : r ≤ t)
    (hc : Q.scanCost o A + Q.buildCost o A r ≤ graphicBound m t q) :
    Q.operations o A r test ≤ opBound n m t b Q.q q :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Q.matrixCount_le hb)
    (Q.minimizerCount_le o A hr)) hc) (Q.assemble_calls o A test hr)

def bitBound (n m t b k : ℕ) :=
  let u := m*t
  3*inputBits n m t b k + 2*(precision n m t b + 2) +
    Form.minorBits u (dataBits u u b) + weightBits u b

def bound (N : ℕ) := opBound N N N N N N + bitBound N N N N N

set_option maxHeartbeats 2000000 in
theorem bound_poly : Poly bound := by
  change Poly (fun N => bound N)
  simp only [bound,opBound,matrixBound,graphicBound,bitBound,precision,inputBits,originalBits,
    representationBits,dataBits,matrixBits,commonBits,weightBits,fuel,factorBits,
    coeffBits,pivotBits,rowBits,Form.minorBits]
  repeat' first | exact Time.Poly.id | exact Time.Poly.const _ | apply Time.Poly.add | apply Time.Poly.mul

end Bundle
end ThinTrees
