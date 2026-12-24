module

public import ThinTrees.Certificates
public import ThinTrees.FormClasses
public import ThinTrees.MarkedPacking

@[expose] public section

/-! # Lemma 2.3 with both outcomes

For each center use only radii attained at vertices. Once those cuts pass,
use the one chosen cyclic matching of each colour. A failure retains the
center and radius or a failed program on that matching. The grouping for
the packing estimate is the same one used to select the matching.
-/

noncomputable section
namespace ThinTrees.Refined
open Finset Filter

variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  (A : Refined T) {I : Type} [Fintype I] {M : Marked.Instance I (Fin A.q) (Fin (n+1))}

/-- A ball cut is specified by two vertices and the smaller pure side. -/
def BallTrigger (M : Marked.Instance I (Fin A.q) (Fin (n+1))) (i : Fin A.q)
    (U W : Finset (Fin ((A.site i).rank+1))) : Prop :=
  ∃ v u y, let s := M.ball v (M.d v u)
    U = (A.site i).pureSites s y ∧ W = (A.site i).pureSites s (!y)

omit [Fintype I] in
theorem ball_radius (h : M.Geometry) (v : Fin (n+1)) {a : ℝ} (ha : 0 ≤ a) :
    ∃ u, M.ball v a = M.ball v (M.d v u) := by
  let S := univ.filter fun u => M.d v u ≤ a
  have hv : v ∈ S := mem_filter.mpr ⟨mem_univ _,(h.diag v).le.trans ha⟩
  obtain ⟨u,hu,hmax⟩ := S.exists_max_image (M.d v) ⟨v,hv⟩
  refine ⟨u,?_⟩
  funext z
  have he : M.d v z ≤ a ↔ M.d v z ≤ M.d v u :=
    ⟨fun hz => hmax z (mem_filter.mpr ⟨mem_univ _,hz⟩),
      fun hz => hz.trans (mem_filter.mp hu).2⟩
  simp only [Marked.Instance.ball,he]

theorem check_balls (hm : A.pool.Marks M) (ha : M.A = T.load)
    (he : M.κ = (kappa t : ℝ)) (h : M.Geometry)
    (ht : 200 * (tau t : ℝ) ≤ t) (hk : 4 * (kappa t : ℝ) * Real.sqrt t ≤ tau t) :
    (∃ i U W, A.BallTrigger M i U W ∧ (A.site i).Test t (tau t) U W) ∨ M.BallTests 100 := by
  classical
  by_cases ok : ∀ v u i y, let s := M.ball v (M.d v u)
    ¬ (A.site i).Test t (tau t) ((A.site i).pureSites s y) ((A.site i).pureSites s (!y))
  case neg =>
    push Not at ok
    obtain ⟨v,u,i,y,hfail⟩ := ok
    exact .inl ⟨i,_,_,⟨v,u,y,rfl,rfl⟩,not_not.mp hfail⟩
  right
  intro v a h0
  obtain ⟨u,hu⟩ := A.ball_radius h v h0
  rw [hu]
  let s := M.ball v (M.d v u)
  have ht' : (tau t : ℝ) ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) (tau t)]
  rw [le_div_iff₀ h.κ_pos,he,ha,mul_comm _ (kappa t : ℝ),mul_sum]
  refine (sum_le_sum (fun i _ => A.minority_of_cut hm hk ht' s i (ok v u i))).trans ?_
  change (∑ i : Fin A.q, ((A.site i).crossings s + 2 * (A.site i).branchCost s t)) ≤ _
  rw [sum_add_distrib,← mul_sum]
  change _ ≤ 100 * T.load s
  linarith only [A.links_sum s,A.branch_sum s ht,T.nonneg s]

variable [DecidableEq I]

/-- Either a ball produces these shores or the test on the selected list
in this quotient fails. Empty lists do not generate programs. -/
def Trigger (L : M.Selection) (i : Fin A.q)
    (U W : Finset (Fin ((A.site i).rank+1))) : Prop :=
  A.BallTrigger M i U W ∨ (L.S i).Nonempty ∧ A.Miss M i (L.S i) (L.g i)

def SplitBy (L : M.Selection) : Prop :=
  ∃ i U W, A.Trigger L i U W ∧ (A.site i).Test t (tau t) U W

def CheckedAll (L : M.Selection) : Prop :=
  ∀ i, (L.S i).Nonempty → A.Checked M i (L.S i) (L.g i)

/-- Scan a finite list of tests, stopping at a failure. -/
private theorem scan {α : Type} {fail pass : α → Prop} (S : Finset α)
    (check : ∀ i, fail i ∨ pass i) : (∃ i ∈ S, fail i) ∨ ∀ i ∈ S, pass i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact .inr (by simp)
  | @insert i S hi ih =>
    rcases check i with h | h
    · exact .inl ⟨i,mem_insert_self _ _,h⟩
    rcases ih with ⟨j,hj,hbad⟩ | ok
    · exact .inl ⟨j,mem_insert_of_mem hj,hbad⟩
    right
    intro j hj
    rcases mem_insert.mp hj with rfl | hmem
    · exact h
    exact ok j hmem

theorem check_pairs (L : M.Selection) (tests : Site.Demand.AllTests t) (hm : A.pool.Marks M)
    (ha : M.A = T.load) (he : M.κ = (kappa t : ℝ)) (ht : 200 * (tau t : ℝ) ≤ t) :
    A.SplitBy L ∨ (A.CheckedAll L ∧ L.Passes) := by
  have check (i : Fin A.q) :
      (∃ U W, A.Trigger L i U W ∧ (A.site i).Test t (tau t) U W) ∨
      ((L.S i).Nonempty → A.Checked M i (L.S i) (L.g i) ∧
        ∀ s, M.coefficient (L.S i).card *
          (∑ j ∈ L.S i, if M.opp s j (L.g i j) then (1:ℝ) else 0) ≤
          (A.site i).crossings s + 5 * (A.site i).branchCost s t) := by
    by_cases hs : (L.S i).Nonempty
    · rcases A.query tests hm he i _ _ hs (L.color i) (L.inj i) with ⟨miss,U,W,h⟩ | good
      · exact .inl ⟨U,W,.inr ⟨hs,miss⟩,h⟩
      exact .inr (fun _ => good)
    exact .inr (fun h => (hs h).elim)
  rcases scan univ check with ⟨i,_,bad⟩ | ok
  · exact .inl ⟨i,bad⟩
  refine .inr ⟨fun i hs => (ok i (mem_univ _) hs).1,?_⟩
  refine ⟨fun i => (A.site i).crossings, fun i s => (A.site i).branchCost s t,
    by rw [ha]; exact A.links_sum, by rw [ha]; exact fun s => A.branch_sum s ht, ?_,
    fun i hs => (ok i (mem_univ _) hs).2⟩
  intro i s
  have hb : 0 ≤ (A.site i).branchCost s t := by unfold Site.branchCost; split <;> positivity
  exact add_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) hb)

theorem check_marks (tests : Site.Demand.AllTests t) (hm : A.pool.Marks M)
    (ha : M.A = T.load) (he : M.κ = (kappa t : ℝ)) (h : M.Geometry)
    (ht : 200 * (tau t : ℝ) ≤ t) (hk : 4 * (kappa t : ℝ) * Real.sqrt t ≤ tau t) :
    A.SplitBy h.selection ∨
      (A.CheckedAll h.selection ∧ h.selection.Passes ∧ M.BallTests 100) := by
  rcases A.check_balls hm ha he h ht hk with ⟨i,U,W,hb,split⟩ | hb
  · exact .inl ⟨i,U,W,.inl hb,split⟩
  rcases A.check_pairs h.selection tests hm ha he ht with split | ⟨hc,hp⟩
  · exact .inl split
  exact .inr ⟨hc,hp,hb⟩

/-- Lemma 2.3. The uniform constant and the threshold precede the graph,
the current family, the mark labels and the metric. The success branch
also records which pair programs have passed. -/
theorem marked_or_split :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t : ℕ in atTop,
      ∀ {n m : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
        (A : Refined T) {I : Type} [Fintype I] [DecidableEq I]
        {M : Marked.Instance I (Fin A.q) (Fin (n+1))},
        A.pool.Marks M → M.A = T.load → M.κ = (kappa t : ℝ) → M.D = Form.length T M.d →
        ∀ h : M.Geometry, A.SplitBy h.selection ∨ (A.CheckedAll h.selection ∧
          ∃ z, M.Certificate z ∧ ∑ i, M.r i ≤ K * (M.W + (M.D + M.form z M.d) / M.κ)) := by
  obtain ⟨K,hK,estimate⟩ := Marked.Instance.marked 100 (by norm_num)
  refine ⟨K,hK,?_⟩
  filter_upwards [Site.Demand.metric_tests,Site.tau_small,Site.saving] with t tests ht hk
  intro n m G x T A I _ _ M hm ha he hd h
  rcases A.check_marks tests hm ha he h ht.2 hk.2 with split | ⟨hc,hp,hb⟩
  · exact .inl split
  exact .inr ⟨hc,estimate h hp hb (Form.makeCopies A.pool M ha hd)⟩

end ThinTrees.Refined
