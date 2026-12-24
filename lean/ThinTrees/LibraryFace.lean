module

public import ThinTrees.Partition
public import ThinTrees.LibraryAlgorithms

@[expose] public section

/-! # The face algorithm with fixed optimization procedures

Only the matrix signing routine and the verified rational LP machine
are inputs. No numerical threshold or terminal SDP solver is used.
The packing budget covers both the integer minimum and the explicit
copy execution of graphic matroid partition.
-/

noncomputable section
namespace ThinTrees.Library
open Marginal CostLP FaceAlgorithm PackingAlgorithm

section Packing

variable (P : MatroidPartition)

def faceBudget : ℕ → ℕ := packingBudget fun z =>
  MoveSearch.SFM.queries z + (P.queryBound z + Copies.budget P.queryBound z)

theorem faceBudget_poly : Time.Poly (faceBudget P) :=
  packingBudget_poly (MoveSearch.SFM.queries_poly.add
    (P.query_poly.add (Copies.budget_poly P.query_poly)))

variable {N m r c : ℕ} (hm : m ≤ N*N) (hr : r ≤ N) (hc : c ≤ 2*N*N+1)

include hm hr hc in
theorem partition_budget :
    P.queries (m+r+m*c) + Copies.budget (fun _ => P.queries (m+r+m*c)) N ≤
      faceBudget P N := by
  have hs : N*N ≤ packingSize N := by unfold packingSize; omega
  have hn := (Nat.le_mul_self N).trans hs
  have hd := hm.trans hs
  have hq : P.queries (m+r+m*c) ≤ P.queryBound (packingSize N) := by
    apply P.poly.mono
    apply Nat.add_le_add (Nat.add_le_add hd (hr.trans hn))
    exact Nat.mul_le_mul hd (hc.trans (by gcongr))
  refine le_trans (Nat.add_le_add hq ?_) (Nat.le_add_left _ (MoveSearch.SFM.queries (packingSize N)))
  have hk : Copies.copyBound N ≤ Copies.copyBound (packingSize N) := by
    unfold Copies.copyBound
    gcongr
  simp only [Copies.budget]
  gcongr

include hm hr hc in
theorem minimum_budget :
    MoveSearch.SFM.queries (m + ((r+c)*m).size + 1) ≤ faceBudget P N := by
  refine le_trans (MoveSearch.SFM.queries_poly.mono ?_) (Nat.le_add_right _ _)
  have hs : ((r+c)*m).size ≤ (r+c)*m := Nat.size_le.mpr Nat.lt_two_pow_self
  have hh : r+c ≤ 2*(N+(2*N*N+1)) := by omega
  exact Nat.succ_le_succ (Nat.add_le_add hm (hs.trans (Nat.mul_le_mul hh hm)))

private def withPartition {q Q : ℕ} (o : Optimizer m r c q)
    (part : Partition m r c Q) (h : q ≤ Q) : Optimizer m r c Q where
  plan := o.plan
  minimizes := ⟨o.minimizes.correct,fun f hs hw => (o.minimizes.calls f hs hw).trans h⟩
  partition := some part

def faceRank (N m r c : ℕ) (hm : m ≤ N*N) (hr : r ≤ N) (hc : c ≤ 2*N*N+1) :
    Optimizer m r c (faceBudget P N) :=
  withPartition (MatroidPartition.rankSolver m r c)
    ((P.solve m r c).toPartition (N := N) hm hr hc (partition_budget P hm hr hc))
    (minimum_budget P hm hr hc)

end Packing

def faceSolvers (signing : Discrepancy.MatrixSigning) : Solvers (faceBudget MatroidPartition.verified) :=
  ⟨signing.signer,faceRank MatroidPartition.verified⟩

/-- The same tree witnesses face membership and all cut bounds. The
input-length exponent and thinness constant are fixed before the graph. -/
def FaceResults (signing : Discrepancy.MatrixSigning) (M : DenseLP.Machine) : Prop :=
  ∃ Cf : ℝ, 0 < Cf ∧ ∃ e : ℕ, ∀ {n m : ℕ} (G : Graph (n+1) m)
    (x : QVector m) (hx : real x ∈ G.poly),
    let V := faceSolvers signing
    let U := guardedFace IntegerCut.edmondsKarp V M.solver.deletion G
    let W := Refined.Proposal.cost IntegerCut.edmondsKarp V M.solver.deletion G
    let T := (U.evaluate hx).1
    T ∈ G.faceBases (real x) ∧ G.Thin Cf (real x) T ∧
    Fintype.card (U.product x hx).InitialRecord ≤ 2*m*n ∧
    U.charged hx + U.extra W hx ≤ ((BinaryInput.base G x).length+2)^e

theorem faceResults (signing : Discrepancy.MatrixSigning) (M : DenseLP.Machine) :
    FaceResults signing M := by
  let j := faceBudget MatroidPartition.verified
  have hj : Time.Poly j := faceBudget_poly _
  have hp := Refined.Proposal.poly hj
  obtain ⟨τ,hτ⟩ := Refined.Proposal.cutoff (q := j)
  obtain ⟨_,Cf,hf,hface⟩ := face_of_near Refined.width_poly hj τ (by norm_num : (0:ℝ) ≤ 205)
  obtain ⟨e,he⟩ := (expandedFace_poly hj hp).power_bound
  refine ⟨Cf,hf,e,?_⟩
  intro n m G x hx V U W T
  let D := IntegerCut.edmondsKarp
  let lp := M.solver.deletion
  obtain ⟨F,hm⟩ := hface _ (hτ G D V lp.toSolver) V (IntegerCut.routine D m)
    (prepare D G) (membership D G (by omega))
  obtain ⟨heq,hcopies,_⟩ := hm x hx
  obtain ⟨ht,hs⟩ := F.spec x hx
  rw [heq] at ht hs
  have hw : W.Bounded (Refined.Proposal.bound j) := Refined.Proposal.bounded D V lp G hj
  have hcost := Procedures.expanded_charged W U hj hp hw hx
  have hlen := Nat.le_of_succ_le (BinaryInput.base_bound hx)
  exact ⟨ht,hs,hcopies,hcost.trans ((he _).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_right hlen _) _))⟩

end ThinTrees.Library
