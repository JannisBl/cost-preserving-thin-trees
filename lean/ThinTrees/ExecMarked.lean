module

public import ThinTrees.ExecMarkedInput
public import OAI.Optimization.LinearProgramming.Optimization

@[expose] public section

/-! # The polynomial-time marked-edge lemma

The binary inputs are the distance matrix, the sites, and a list giving
the oriented endpoints, rational radius and record address of every mark.
The output is a refinement or a list of weighted pair expressions.
An expression with centers x and x' and other ends y and y' contributes
its coefficient times the difference d(x,x') - d(x,y) - d(x',y').
-/

namespace ThinTrees.Runtime.MarkedRun
open Centers Form Refined Finset Filter
open Marked.Instance

noncomputable section

/-- The bound is uniform over all graphs, metrics, site systems and
mark lists. Geometry allows equal endpoints and pseudometrics. -/
def Specification (algorithm : Input → Answer) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t : ℕ in atTop,
    ∀ {n m : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
      (A : Refined T) {I : Type} [Fintype I] [DecidableEq I]
      (M : Marked.Instance I (Fin A.q) (Vertex n)) (o : LeafLP.Order I)
      (r : I → A.pool.Edge) (q : I → ℚ) (d : Vertex n → Vertex n → ℚ),
      M.Geometry → M.A = T.load → M.κ = (kappa t : ℝ) → M.D = Form.length T M.d →
      (∀ i, M.color i = (r i).1) →
      (∀ z, (univ.filter (fun i => r i = z)).card ≤ 2) →
      (∀ i, (M.x i = G.src (A.pool.label (r i)) ∧ M.y i = G.dst (A.pool.label (r i))) ∨
            (M.y i = G.src (A.pool.label (r i)) ∧ M.x i = G.dst (A.pool.label (r i)))) →
      (∀ i, (q i:ℝ) = M.r i) → (∀ u v, (d u v:ℝ) = M.d u v) →
      let y := algorithm (input M o r q d)
      (∃ w : Fault A, y.1 = Deletion.Visit.found w.index.val
          (Deletion.Round.ids w.left) (Deletion.Round.ids w.right)) ∨
        (y.1 = [] ∧ (∀ l ∈ y.2, ∀ p ∈ l, 0 ≤ p.1) ∧
          (∀ s : Vertex n → Bool, value y.2 (Marked.cut s) ≤ 21 * T.load s) ∧
          0 ≤ value y.2 M.d ∧
          ∑ i, M.r i ≤ K * (M.W + (Form.length T M.d + value y.2 M.d) / (kappa t : ℝ)))

theorem correct (B : DenseLP.Machine) : Specification (run B) := by
  refine ⟨markedFactor,markedFactor_nn,?_⟩
  filter_upwards [favorable] with t ht
  intro n m G x T A I _ _ M o r q d hg ha hk hl hc hp he hq hd
  obtain ⟨a,hu,hD,hidx⟩ := chart M o r q d hg hc hq hd
  obtain ⟨L,s,hs,hw⟩ := choice_spec B a r hidx hc hp he d hD ha hk hl ht.gate
  simp only [run,hu]
  rcases hw with ⟨hpass,hz⟩|⟨_,hfalse⟩|⟨i,u,w,hsplit,hcause⟩
  · obtain ⟨hcert,hsize⟩ := hz
    refine .inr ⟨hpass,nonnegative _,fun v => ?_,?_,?_⟩
    · rw [value_eq a hk L s hs,← ha]
      exact hcert.cuts v
    · rw [value_eq a hk L s hs]
      exact hcert.gain
    rw [value_eq a hk L s hs,← hl,← hk]
    exact hsize
  · exact (hfalse ⟨ht.gate,ht.demand⟩).elim
  exact .inl ⟨⟨i,u,w,hcause⟩,hsplit⟩

/-- Lemma marked, with the uniform rational LP implementation instantiated. -/
theorem machine : ∃ algorithm : Input → Answer,
    RunsInPolyTime encInput encAnswer algorithm ∧ Specification algorithm := by
  obtain ⟨P⟩ := DenseLP.machine_of_optimization
    OAI.Optimization.LinearProgramming.strongly_polynomial_optimization
  exact ⟨run P,runs_iff.mpr (run_time P),correct P⟩

end
end ThinTrees.Runtime.MarkedRun
