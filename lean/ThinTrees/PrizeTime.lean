module

public import ThinTrees.PrizeExecution

@[expose] public section

/-! # Uniform polynomial bounds for Theorem 1.4 at an independence oracle -/

namespace ThinTrees.PrizeAlgorithm
open Marginal MoveSearch Optimization
variable {m n Λ₀ : ℕ} {Cf : ℝ} {G : Graph n m} {x d p : QVector m}
  {η : ℚ} {B : Set (Label m)} {oracle : Label m → Bool} {o : Oracles m}

def workBound (f : ℕ → ℕ) (b : ℕ) :=
  queryLimit f b + (trialCount b + 1) * (dimension (levelBound b) + coefficientWork (levelBound b) +
    (2*b+1)*(searches (levelBound b)+1)*(thresholdWidth (levelBound b)+1) + countLimit b + 1)

theorem work_poly {f : ℕ → ℕ} (hf : Time.Poly f) : Time.Poly (workBound f) := by
  let a := (layout_poly.comp level_poly).add (coefficient_poly.comp level_poly)
  let h := (((Time.Poly.const 2).mul .id).add (.const 1)).mul
    ((searches_poly.comp level_poly).add (.const 1))
  let k := h.mul ((threshold_poly.comp level_poly).add (.const 1))
  exact (query_poly hf).add ((trial_poly.add (.const 1)).mul (((a.add k).add count_poly).add (.const 1)))

/-- Charge the actual adaptive independence queries and the quantitative
program bounds for each nonempty level. The work inside a GLS or a dKV call
is separate. The reference face routine is called once before the search. -/
def charges (b q r : ℕ) :=
  q + (r+1) * (dimension (levelBound b) + coefficientWork (levelBound b) +
    (2*b+1)*(searches (levelBound b)+1)*(thresholdWidth (levelBound b)+1) + countLimit b + 1)

theorem Half.execution (A : Half m Λ₀) (F : FaceRoutine G Cf)
    (hn : 0 < n) (hf : 0 < Cf) (hΛ : 1 ≤ Λ₀)
    (hq : A.queries = o.queries) (hr : A.run = o.run)
    {f : ℕ → ℕ} (hpoly : Time.Poly f) (hor : RankQueries o f)
    (hx : real x ∈ G.poly) (ht : Correct B oracle) (hb : B.Nonempty) (hex : HasExchange B)
    (hd : ∀ i, 0 ≤ real d i) (hdx : ∀ i, real d i ≤ real x i) (hi : real d ∈ independencePoly B)
    (hp : ∀ i, 0 ≤ real p i) (he : (0:ℝ) < η) (hu : (η:ℝ) < 1) :
    let b := inputSize n x d p η
    let w := walk G (F.run x)
    let path := A.logSearch G w p d η oracle 0 (Nat.clog 2 m + 1)
    let plan := A.solve F x d p η
    let I := plan.run oracle
    Traced G w p η b (trialCount b) I path ∧ w.length ≤ 2*m+1 ∧
    plan.cost oracle ≤ queryLimit f b ∧
    charges b (plan.cost oracle) path.2.length ≤ workBound f b ∧
    (∀ c ∈ path.2, ∃ cfg : Parameters (oddSet c.state),
      A.increments G w p η c.guess c.level c.state =
        cfg.plan (o.searcher (2^c.level)) (2^c.level) (base c.state) p (accuracy η c.level) ∧
      Ready o p (accuracy η c.level) cfg (levelBound b)) ∧
    I ∈ independentSets B ∧ (1-(η:ℝ))*cost (real p) (real d) ≤ cost (real p) (incidence I) ∧
    G.Thin (constant Cf Λ₀/(η:ℝ)^20) (real x) I := by
  intro b w path plan I
  have h := input_size n x d p he hu
  have hbits : Marginal.bits p ≤ b := by unfold b inputSize; omega
  obtain ⟨hT,_⟩ := F.spec x hx
  obtain ⟨hw,hl,_⟩ := walk_spec G hn hT.1.1
  have hh := A.logSearch_spec (G := G) hw ht hb hex hp h hbits hd
    (rank_of_independencePoly hi) 0 (Nat.clog 2 m+1) (by omega)
  have ht' : path.2.length ≤ trialCount b :=
    hh.length.trans (Nat.mul_le_mul (Nat.add_le_add_right ((guesses m).trans h.edges) 1) h.levels)
  obtain ⟨hc,hout⟩ := A.prize_guarantee F hn hf hΛ o hq η he hu x d p hx hd hdx hp B hb hex hi oracle ht
  have hc' := hc.trans (query_bound h hpoly hor)
  refine ⟨⟨hh.output,ht',hh.calls⟩,hl,hc',?_,fun c hmem => (hh.calls c hmem).program hr,hout⟩
  exact Nat.add_le_add hc' (Nat.mul_le_mul_right _ (Nat.succ_le_succ ht'))

end ThinTrees.PrizeAlgorithm
