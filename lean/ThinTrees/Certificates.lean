module

public import ThinTrees.Minority
public import ThinTrees.DemandMarks
public import ThinTrees.SiteSplit

@[expose] public section

/-! # Both certificates on a fully refined family

The metric programs and the extraction of a failed test are in
`DemandTest`. No further split is possible on a terminal quotient, so
its pairs of records pass the test on all original cuts. The ball test
uses the smaller pure shore and the mixed children.
-/

noncomputable section
namespace ThinTrees
open Finset Filter

variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}

theorem Refined.tested (A : Refined T) (stable : ∀ i, (A.site i).Stable t)
    (tests : Site.Demand.AllTests t)
    (ht : 200 * (tau t : ℝ) ≤ t) (hp : 0 < kappa t)
    (hk : 4 * (kappa t : ℝ) * Real.sqrt t ≤ tau t) : A.pool.Tested := by
  intro I _ M hm ha he
  have hk' : 0 < M.κ := by rw [he]; positivity
  have ht' : (tau t : ℝ) ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) (tau t)]
  have h (s) (i) := A.minority_bound stable hm hk ht' s i
  have hb (s) (i) : 0 ≤ (A.site i).branchCost s t := by
    unfold Site.branchCost
    split <;> positivity
  constructor
  · refine ⟨fun i => (A.site i).crossings, fun i s => (A.site i).branchCost s t,
      by rw [ha]; exact A.links_sum, by rw [ha]; exact fun s => A.branch_sum s ht, ?_, ?_⟩
    · intro i s
      exact add_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (hb s i))
    exact A.pair_test stable tests hm he
  · intro v a _
    let s := M.ball v a
    rw [le_div_iff₀ hk',he,ha,mul_comm _ (kappa t : ℝ),mul_sum]
    refine (sum_le_sum (fun i _ => h s i)).trans ?_
    change (∑ i : Fin A.q, ((A.site i).crossings s + 2 * (A.site i).branchCost s t)) ≤ _
    rw [sum_add_distrib,← mul_sum]
    change _ ≤ 100 * T.load s
    linarith only [A.links_sum s,A.branch_sum s ht,T.nonneg s]

theorem Site.canSplit (nw : TreePackingTheorem) (ht : 0 < t) (hb : 200 * (tau t : ℝ) ≤ t) :
    Site.CanSplit G t := by
  refine ⟨hb,?_⟩
  intro P q U W hc hrate hs h
  have hq := (Site.reserve_lower (t := t) P.pos).trans hrate.lower
  have h₀ : 0 < (t:ℝ) := by positivity
  exact Site.split nw hc hs h (by linarith) hrate.upper (Nat.cast_nonneg _)
    (by linarith)

end ThinTrees
