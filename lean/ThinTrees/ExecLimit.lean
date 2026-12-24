module

public import ThinTrees.ExecJoint
public import ThinTrees.CommonBound

@[expose] public section

/-! # The real conclusions at exactly the constants of the machines

The rational routines supply each term in the two limiting arguments.
For a general matroid we use the characteristic function of independence
as the oracle on masks. No decidability assumption on a real input
or time bound for that characteristic function is needed. -/

namespace ThinTrees.Runtime.ExecPrize
open Marginal PrizeAlgorithm

variable {Cf : ℝ} {Λ : ℕ} {f : Reduction.Face} {U : CostLP.IntegerCut.EK.UniformProgram}
  {M : DenseLP.Machine}

theorem face_real (h : Reduction.FaceCorrect Cf f) : FaceTreeAt Cf := by
  intro n m hn G x hx
  cases n with
  | zero => omega
  | succ n => exact face_limit (tree h n m G) hx

theorem prize_real (h : PrizeSpec (constant Cf Λ) (prize M f)) :
    ∀ η : ℝ, 0 < η → η < 1 → PrizeAt η (constant Cf Λ / η^20) := by
  classical
  apply prize_limit
  intro η he hu n m hn G x rx hx B hb hex d rd hd hdx hi p rp hp
  obtain ⟨u,rfl⟩ := rx.vector
  obtain ⟨v,rfl⟩ := rd.vector
  obtain ⟨w,rfl⟩ := rp.vector
  cases n with
  | zero => omega
  | succ n =>
    let read (a : List Bool) := Finset.univ.filter (fun i : Fin m => a.getD i.val false)
    have eq (I : Label m) : read (maskOf I) = I := by
      ext i
      simp only [read,Finset.mem_filter,Finset.mem_univ,true_and,mask_lookup,decide_eq_true_eq]
    let o (a : List Bool) := decide (read a ∈ independentSets B)
    have ho : MoveSearch.Correct B (fun I => o (maskOf I)) := by
      intro I
      simp only [o,eq,decide_eq_true_eq]
    obtain ⟨I,hI,_,hw,ht⟩ := h G u v w η B o hx ho hb hex hd hdx hi hp he hu
    exact ⟨I,hI,hw,ht⟩

structure Conclusions (Cf : ℝ) (Λ : ℕ) : Prop where
  face : FaceTreeAt Cf
  prize : ∀ η : ℝ, 0 < η → η < 1 → PrizeAt η (constant Cf Λ / η^20)
  cost_and_marginals : ∀ {n m : ℕ}, 0 < n → ∀ (G : Graph n m) (x : EdgeVec m), x ∈ G.poly →
    CostRounding G (combined Cf Λ) x ∧ ExactMarginals G (combined Cf Λ) x ∧
      (RationalPoint x → RationalMarginals G (combined Cf Λ) x)

theorem Guarantees.real_results (h : Guarantees U M Cf Λ f) (hCf : 0 < Cf) :
    Conclusions Cf Λ := by
  have hf : FaceTreeAt Cf := face_real h.algorithms.face
  have hp := prize_real h.general
  have hh : HalfPrizeAt (constant Cf Λ / (1/2)^20) := by
    intro n m hn G x hx B hb hex d hd hdx hi p hw
    obtain ⟨I,hI,hp',ht⟩ := hp (1/2) (by norm_num) (by norm_num)
      hn G x hx B hb hex d hd hdx hi p hw
    exact ⟨I,hI,by linarith,ht⟩
  refine ⟨hf,hp,?_⟩
  intro n m hn G x hx
  have := h.prize_pos
  have hc := cost_of_rounding hf hh (by positivity) hn hx
  exact ⟨hc,(cost_iff_marginals G _ x).mp hc,hc.rational_marginals⟩

end ThinTrees.Runtime.ExecPrize
