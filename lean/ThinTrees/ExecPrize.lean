module

public import ThinTrees.ExecGeneral
public import ThinTrees.ExecOracle

@[expose] public section

/-! # Deterministic approximate prize preservation with oracle access

The oracle receives only masks of the declared length. The same
algorithm works for every matroid, prize point and accuracy. Time
includes preparation, testing and recording each successive request. -/

namespace ThinTrees.Runtime.ExecPrize
open Marginal PrizeAlgorithm Turing.MultiTapeTM
open ExecOracle (Test Machine check)
open Reduction (Face FaceCorrect Components)
open ExecSearch (width encInstance input)

variable (M : DenseLP.Machine)

def prize (f : Face) (o : Test) (x : ExecSearch.Instance) :=
  ExecSearch.run f (increment M) (check (width x) o) x

theorem prize_time {f : Face} (ht : RunsInPolyTime encPoint encBits f) :
    Machine (prize M f) encInstance encBits width :=
  (ExecSearch.run_time ht (increment_time M)).machine ExecSearch.width_time

def PrizeSpec (C : ℝ) (alg : Test → ExecSearch.Instance → List Bool) : Prop :=
  ∀ {n m} (G : Graph (n+1) m) (x d p : QVector m) (η : ℚ)
    (B : Set (Label m)) (o : Test), real x ∈ G.poly →
    MoveSearch.Correct B (fun I => o (maskOf I)) → B.Nonempty → HasExchange B →
    (∀ i, 0 ≤ real d i) → (∀ i, real d i ≤ real x i) → real d ∈ independencePoly B →
    (∀ i, 0 ≤ real p i) → 0 < η → η < 1 →
    ∃ I ∈ independentSets B, alg o (input G x d p η) = maskOf I ∧
      (1-(η:ℝ))*cost (real p) (real d) ≤ cost (real p) (incidence I) ∧
      G.Thin (C / (η:ℝ)^20) (real x) I

theorem prize_spec {Cf : ℝ} {Λ : ℕ} {D : Components Cf Λ} {f : Face}
    (ha : Reduction.FaceAgreement D f) (hi : ExecSearch.Implements D.half (increment M))
    (hCf : 0 < Cf) (hΛ : 1 ≤ Λ) : PrizeSpec (constant Cf Λ) (prize M f) := by
  intro n m G x d p η B o hx ho hb hex hd hdx hind hp he hu
  unfold prize
  rw [ExecSearch.width_input]
  apply ExecSearch.run_spec ha hi hCf hΛ hx _ hb hex hd hdx hind hp he hu
  simpa only [ExecOracle.check_mask] using ho

theorem general (ls : LightSpanner) :
    ∃ Λ : ℕ, 1 ≤ Λ ∧ ∀ {Cf : ℝ} {f : Face}, 0 < Cf → FaceCorrect Cf f →
      RunsInPolyTime encPoint encBits f →
      0 < constant Cf Λ ∧ PrizeSpec (constant Cf Λ) (prize M f) ∧
        Machine (prize M f) encInstance encBits width := by
  obtain ⟨Λ,hΛ,hA⟩ := explicit_half M ls
  choose A _ hplan using hA
  refine ⟨Λ,hΛ,?_⟩
  intro Cf f hCf hf ht
  let D : Components Cf Λ := ⟨A,tree hf⟩
  have ha : Reduction.FaceAgreement D f := face_agrees hf A
  have hi : ExecSearch.Implements D.half (increment M) := implements M D.half hplan
  exact ⟨constant_pos hCf Λ,prize_spec M ha hi hCf hΛ,prize_time M ht⟩

end ThinTrees.Runtime.ExecPrize
