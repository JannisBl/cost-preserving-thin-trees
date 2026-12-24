module

public import ThinTrees.Algorithms
public import ThinTrees.ForestCopies

@[expose] public section

/-! # The matroid partition route of Section 2.1

The supplied partition procedure takes the explicit edge copies and the
graphic independence oracle. The only answer required is a maximum family
of disjoint forests. The same procedure handles the initial floors, the
search after signing, sparsification, tail orientations and pruning.
-/

noncomputable section
namespace ThinTrees
open FaceAlgorithm PackingAlgorithm PackingAlgorithm.Copies PrizeAlgorithm

/-- A polynomial query bound in the number of labels, forests and copies.
The bound on copies here is the product of the two input bounds. -/
structure MatroidPartition where
  queries : ℕ → ℕ
  poly : Time.Poly queries
  solve : ∀ m r c, Explicit m r c (queries (m+r+m*c))

namespace MatroidPartition

variable (P : MatroidPartition) (R : OptimizationRoutines)

def queryBound (z : ℕ) := P.queries (z+z+z*(2*z*z+1))

theorem query_poly : Time.Poly P.queryBound :=
  P.poly.comp ((Time.Poly.id.add .id).add
    (.mul .id (.add (.mul (.mul (.const 2) .id) .id) (.const 1))))

def common (z : ℕ) := R.queries z + (P.queryBound z + Copies.budget P.queryBound z)

theorem common_poly : Time.Poly (P.common R) :=
  R.poly.add (P.query_poly.add (Copies.budget_poly P.query_poly))

theorem size {N m r c : ℕ} (hm : m ≤ N*N) (hr : r ≤ N) (hc : c ≤ 2*N*N+1) :
    P.queries (m+r+m*c) + Copies.budget (fun _ => P.queries (m+r+m*c)) N ≤
      packingBudget (P.common R) N := by
  have hs : N*N ≤ packingSize N := by unfold packingSize; omega
  have hn := (Nat.le_mul_self N).trans hs
  have hd := hm.trans hs
  have hq : P.queries (m+r+m*c) ≤ P.queryBound (packingSize N) := by
    apply P.poly.mono
    apply Nat.add_le_add (Nat.add_le_add hd (hr.trans hn))
    exact Nat.mul_le_mul hd (hc.trans (by gcongr))
  refine le_trans (Nat.add_le_add hq ?_) (Nat.le_add_left _ (R.queries (packingSize N)))
  have hk : copyBound N ≤ copyBound (packingSize N) := by unfold copyBound; gcongr
  simp only [Copies.budget]
  gcongr

def routines : OptimizationRoutines :=
  { R with
    queries := P.common R
    poly := P.common_poly R
    calls := fun m k => (R.calls m k).trans (Nat.le_add_right _ _)
    partition := fun N m r c hm hr hc =>
      some ((P.solve m r c).toPartition (N := N) hm hr hc (P.size R hm hr hc)) }

variable (signing : Discrepancy.MatrixSigning) {N n m r c : ℕ}
    (hm : m ≤ N*N) (hr : r ≤ N) (hc : c ≤ 2*N*N+1)
    (G : Graph (n+1) m) (b : ℕ) (v : Fin m → ℕ)

/-- The three callers only need a maximum partition in the quotient.
The implementation in ThinTrees.Partition minimizes the rank objective
internally and returns the assigned copies without a tight-set witness. -/
def answer (P : MatroidPartition) (r c : ℕ) (G : Graph (n+1) m) (b : ℕ) (v : Fin m → ℕ) :=
  let A := (P.solve m r c).run b v (Copies.acyclic (CostLP.acyclic G))
  (project A.1,A.2)

theorem calls :
    let o := ((P.routines R).helpers signing).rank N m r c hm hr hc
    compute o G b v = P.answer r c G b v ∧
    Partial.pack o G b v = P.answer r c G b v ∧
    testSize o G b v =
      (decide (b*n ≤ ∑ i, ((P.answer r c G b v).1 i).card),(P.answer r c G b v).2) :=
  ⟨rfl,rfl,rfl⟩

include hm hr hc in
/-- Uniform bounds for projecting the entire query list and the answer
and for constructing the explicit copies before the first query. -/
theorem projections (hv : ∀ e, v e ≤ c) (hb : b ≤ r)
    (L : List (Finset (Edge v))) (W : Parts v b) (hl : L.length ≤ P.queries (m+r+m*c)) :
    scans L W ≤ Copies.budget (P.routines R).rankBudget N := by
  exact scans_le hm (hb.trans hr) (fun e => (hv e).trans hc) L W
    (hl.trans ((Nat.le_add_right _ _).trans (P.size R hm hr hc)))

theorem projections_poly : Time.Poly (Copies.budget (P.routines R).rankBudget) :=
  budget_poly (packingBudget_poly (P.common_poly R))

/-- The same `BoundedRun` conclusion as in `algorithms`, with the direct
matroid partition call at all three entry points above. -/
theorem runs (ls : LightSpanner) :
    ∃ (Cf : ℝ) (Λ s d : ℕ), 0 < Cf ∧ 1 ≤ Λ ∧
      0 < PrizeAlgorithm.constant Cf Λ ∧ 0 < combined Cf Λ ∧
      (P.routines R).Runs signing Cf Λ s d := by
  obtain ⟨_,_,_,Cf,Λ,s,d,hf,hΛ,hp,hc,ha,_⟩ := algorithms signing ls (P.routines R)
  exact ⟨Cf,Λ,s,d,hf,hΛ,hp,hc,ha⟩

end MatroidPartition
end ThinTrees
