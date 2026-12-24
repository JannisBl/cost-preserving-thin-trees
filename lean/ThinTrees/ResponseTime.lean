module

public import ThinTrees.ResponseTimeTriangle

@[expose] public section

/-! # Arithmetic and comparison bounds for the final numerical response

This schedule starts with the normalized panel and, on the metric
branch, the matched lists. It includes both maximum searches, the
candidate matrices, the original Laplacian, the penalty blocks, and
the final acceptance test. The numbers of classes and quotients are
bounded before their records are visited. An unused branch can be
omitted from the schedule.
-/

noncomputable section
namespace ThinTrees.Refined.Response
open Form Finset Optimization
variable {n m t b z : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  {P : Pool T} {R : Panel P}

def width (n t : ℕ) := metric n t + triangle n t

def trialsCost (n t b q e tris wins classes : ℕ) :=
  allTrials (ceilingLimit n t) +
  tris*(delta n t b+1) +
  classes*(n*n*chosen n t) +
  wins*(compareCost (gain n t b)+1) +
  (q + e*(compareCost (Prices.priceCost n t b)+1)) +
  e*(t+2) + n*n*width n t + check (width n t) n t b + 1

def winCount {R : Panel P} : Option (Menu R) → ℕ
  | none => 0
  | some F => (classRun F).2.length

def classCount {R : Panel P} : Option (Menu R) → ℕ
  | none => 0
  | some F => F.count

def cost (R : Panel P) (b : ℕ) (F : Option (Menu R)) :=
  trialsCost n t b P.q (∑ f, (siteRun R f).2.length)
    (triangleRun R).2.length (winCount F) (classCount F)

def budget (z : ℕ) := trialsCost z z z z (z*z) ((z+1)*((z+1)*(z+1)))
  (640000000*z) (640000000*z)

theorem poly : Time.Poly budget := by
  unfold budget trialsCost allTrials trialCount trialUnit ceilingLimit delta side
    epsilon compareCost gain check product block trace total width metric lap triangle epsilon
    chosen matrix coefficient Prices.priceCost Prices.diagCost
  repeat' first | exact Time.Poly.id | exact Time.Poly.const _ |
    apply Time.Poly.add | apply Time.Poly.mul

theorem limit (h : PanelBits R b) (F : Option (Menu R)) (hq : P.q ≤ n)
    (hn : n ≤ z) (ht : t ≤ z) (hb : b ≤ z) :
    cost R b F ≤ budget z := by
  have he := P.edge_count.trans (Nat.mul_le_mul ht hn)
  have hw : winCount F ≤ 640000000*z ∧ classCount F ≤ 640000000*z := by
    cases F with
    | none => simp [winCount,classCount]
    | some F =>
      have hf := (choices_bound F).trans (Nat.mul_le_mul_left _ ht)
      exact ⟨(winner_spec h F).2.1.trans_le hf,hf⟩
  have hd := (triangle_spec h).2.1
  have hs : (triangleRun R).2.length ≤ (z+1)*((z+1)*(z+1)) := hd.trans (by gcongr)
  have hc := hq.trans hn
  rw [cost,champions h]
  unfold budget trialsCost allTrials trialCount trialUnit ceilingLimit delta side
    epsilon compareCost gain check product block trace total width metric lap triangle epsilon
    chosen matrix coefficient Prices.priceCost Prices.diagCost
  gcongr <;> first | exact hw.1 | exact hw.2

/-- All intermediate operands of these trials inherit the corresponding
height bounds by `Optimization.Work.bits`. -/
structure Evaluated (R : Panel P) (b : ℕ) : Prop where
  triples :
    (triangleRun R).1 = violation R ∧
    (triangleRun R).2.length ≤ (n+1)*((n+1)*(n+1)) ∧
    ∀ d ∈ (triangleRun R).2, Work (Panel.input R) (delta n t b) d
  lists : ∀ f,
    (siteRun R f).1 = champion R f ∧ (siteRun R f).2.length = P.ne f ∧
    ∀ d ∈ (siteRun R f).2, Work (Panel.input R) (compareCost (Prices.priceCost n t b)) d
  choices : ∀ F : Menu R,
    (classRun F).1 = winner F ∧ (classRun F).2.length = F.count ∧
    (∀ d ∈ (classRun F).2, Work (Panel.input R) (compareCost (gain n t b)) d) ∧
    Work (Panel.input R) (gain n t b) (gainQ R (winner F))
  penalties : ∀ e, Work (Panel.input R) (t+1) (prizes R e)
  prescribed : ∀ X : QMat n, (∃ F : Menu R, X = metricQ F) ∨ (∃ v, X = triResponse t v) →
    (∀ i j, Work (Panel.input R) (width n t) (X i j)) ∧
    (∀ k i j, Work (Panel.input R) (block (width n t) t) ((rowQ R X).blocks k i j)) ∧
    Work (Panel.input R) (check (width n t) n t b) (slack R X) ∧
    (accept R (rowQ R X) = true ↔ 0 ≤ slack R X)

theorem evaluated (h : PanelBits R b) : Evaluated R b := by
  refine ⟨triangle_spec h,champion_spec h,winner_spec h,prize_work R,fun X hx => ?_⟩
  have he (i j : Fin n) : Work (Panel.input R) (width n t) (X i j) := by
    rcases hx with ⟨F,rfl⟩|⟨v,rfl⟩
    · exact (metric_work F i j).mono (Nat.le_add_right _ _)
    exact (triangle_work v i j).mono (Nat.le_add_left _ _)
  exact ⟨he,block_work R he,slack_work h he,accept_sign R X⟩

theorem algorithm :
    ∃ d : ℕ, ∀ {n m t b : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
      {P : Pool T} {R : Panel P}, P.q ≤ n → (∀ k, Height b (asBlocks R k)) →
      Evaluated R b ∧ ∀ F : Option (Menu R), cost R b F ≤ (n+t+b+2)^d := by
  obtain ⟨d,hd⟩ := poly.power_bound
  refine ⟨d,?_⟩
  intro n m t b G x T P R hq hh
  have h := panel_bits_of_height hh
  exact ⟨evaluated h,fun F => (limit h F hq (by omega) (by omega) (by omega)).trans (hd (n+t+b))⟩

end ThinTrees.Refined.Response
