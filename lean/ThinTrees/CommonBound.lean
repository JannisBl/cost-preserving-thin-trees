module

public import ThinTrees.BoundedAlgorithm
public import ThinTrees.FaceLimit
public import ThinTrees.RealPrize
public import ThinTrees.Reduction

@[expose] public section

/-! # Passing to the limit with exactly the constants of the rational routines -/

noncomputable section
namespace ThinTrees
open Marginal CostLP PrizeAlgorithm FaceAlgorithm

variable {m Λ s d : ℕ} {Cf : ℝ} {q j f : ℕ → ℕ} {D : IntegerCut.Solver}
    {lp : Site.Demand.Table.BasicSolver} {S : TableSolver f} {E : Ellipsoid}
    {basic : BasicLP}

theorem RationalPoint.vector {x : EdgeVec m} (h : RationalPoint x) :
    ∃ z : QVector m, real z = x := by
  choose z hz using h
  exact ⟨z,funext hz⟩

namespace BoundedFamily

variable (family : BoundedFamily D lp S E basic q j Cf Λ s d)
    (o : ∀ m, Oracles m) (ho : ∀ m, RankQueries (o m) q) (V : Solvers j)

include family ho V

theorem face : FaceTreeAt Cf := by
  intro n m hn G x hx
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨A,_,_,h⟩ := family m (o m) (ho m)
    obtain ⟨F,_⟩ := h G V
    exact face_limit F hx

theorem prize : ∀ η : ℝ, 0 < η → η < 1 →
    PrizeAt η (PrizeAlgorithm.constant Cf Λ / η^20) := by
  classical
  apply prize_limit
  intro η he hu n m hn G x rx hx B hb hex y ry hy hyx hi p rp hp
  obtain ⟨u,rfl⟩ := rx.vector
  obtain ⟨v,rfl⟩ := ry.vector
  obtain ⟨w,rfl⟩ := rp.vector
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨A,_,_,h⟩ := family m (o m) (ho m)
    obtain ⟨F,hF⟩ := h G V
    let oracle := fun I => decide (I ∈ independentSets B)
    have ht : MoveSearch.Correct B oracle := fun _ => decide_eq_true_iff
    have hs := hF.prize η (by exact_mod_cast he) (by exact_mod_cast hu)
      u v w hx hy hyx hp B hb hex hi oracle ht
    exact ⟨_,hs.2⟩

theorem real_results (hcf : 0 < Cf) :
    FaceTreeAt Cf ∧ (∀ η : ℝ, 0 < η → η < 1 →
      PrizeAt η (PrizeAlgorithm.constant Cf Λ / η^20)) ∧
    ∀ {n m : ℕ}, 0 < n → ∀ (G : Graph n m) (x : EdgeVec m), x ∈ G.poly →
      CostRounding G (combined Cf Λ) x ∧ ExactMarginals G (combined Cf Λ) x ∧
        (RationalPoint x → RationalMarginals G (combined Cf Λ) x) := by
  have hf : FaceTreeAt Cf := family.face o ho V
  have hp := family.prize o ho V
  have hh : HalfPrizeAt (PrizeAlgorithm.constant Cf Λ / (1/2)^20) := by
    intro n m hn G x hx B hb hex y hy hyx hi p hw
    obtain ⟨I,hI,hp',ht⟩ := hp (1/2) (by norm_num) (by norm_num)
      hn G x hx B hb hex y hy hyx hi p hw
    exact ⟨I,hI,by linarith,ht⟩
  refine ⟨hf,hp,?_⟩
  intro n m hn G x hx
  have := PrizeAlgorithm.constant_pos hcf Λ
  have h := cost_of_rounding hf hh (by positivity) hn hx
  exact ⟨h,(cost_iff_marginals G _ x).mp h,h.rational_marginals⟩

end BoundedFamily

/-- One set of constants for Sections 1–3, including the rational
oracle bounds. No implementations of the numerical solvers are used
as hypotheses of the separate mathematical theorem manuscript. -/
theorem common_bound (signing : Discrepancy.RankOneSigning) (ls : LightSpanner)
    (lp : Site.Demand.Table.BasicSolver) (D : IntegerCut.Solver) (S : TableSolver f)
    (E : Ellipsoid) (basic : BasicLP) (hq : Time.Poly q) (hj : Time.Poly j)
    (rank : RankInput j) (o : ∀ m, Oracles m) (ho : ∀ m, RankQueries (o m) q) :
    ∃ (Cf : ℝ) (Λ s d : ℕ), 0 < Cf ∧ 1 ≤ Λ ∧ 0 < PrizeAlgorithm.constant Cf Λ ∧
      0 < combined Cf Λ ∧ BoundedFamily D lp S E basic q j Cf Λ s d ∧
      FaceTreeAt Cf ∧ (∀ η : ℝ, 0 < η → η < 1 →
        PrizeAt η (PrizeAlgorithm.constant Cf Λ / η^20)) ∧
      ∀ {n m : ℕ}, 0 < n → ∀ (G : Graph n m) (x : EdgeVec m), x ∈ G.poly →
        CostRounding G (combined Cf Λ) x ∧ ExactMarginals G (combined Cf Λ) x ∧
          (RationalPoint x → RationalMarginals G (combined Cf Λ) x) := by
  obtain ⟨⟨V⟩,_,_,_,Cf,Λ,s,d,hf,hΛ,hp,hc,ha⟩ :=
    bounded_algorithm signing ls lp D S E basic hq hj rank
  exact ⟨Cf,Λ,s,d,hf,hΛ,hp,hc,ha,ha.real_results o ho V hf⟩

end ThinTrees
