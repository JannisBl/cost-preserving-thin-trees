module

public import ThinTrees.RuntimeBridge

@[expose] public section

/-! # Implementing the component algorithms on their promised inputs

The machine may return any answer on malformed inputs, subject to its
time bound. At a capped optimum the graph is well formed, the point is
in its tree polytope, and the prize vector is nonnegative. Agreement on
this domain therefore suffices for both cost and marginal rounding. -/

namespace ThinTrees.Runtime.Reduction
open Turing.MultiTapeTM RuntimeMarginal Marginal PrizeAlgorithm

variable {Cf : ℝ} {Λ : ℕ} (D : Components Cf Λ) (U : CostLP.IntegerCut.EK.UniformProgram)

def FaceAgreement (f : Face) : Prop :=
  ∀ {n m : ℕ} (G : Graph (n+1) m) (x : QVector m), real x ∈ G.poly →
    f (point G x) = D.face (point G x)

def PrizeAgreement (p : Prize) : Prop :=
  ∀ {n m : ℕ} (G : Graph (n+1) m) (x c : QVector m), real x ∈ G.poly → (∀ i, 0 ≤ c i) →
    p (point G x,List.ofFn c) = D.prize U (point G x,List.ofFn c)

variable (P : DenseLP.Machine) (f : Face) (p : Prize)

structure Verified : Prop where
  face : FaceCorrect Cf f
  face_time : RunsInPolyTime encPoint encBits f
  half : PrizeCorrect (constant Cf Λ / (1/2)^20) p
  half_time : RunsInPolyTime encSignedInput encBits p
  cost : SignedCorrect (combined Cf Λ) (signed P U f p)
  cost_time : RunsInPolyTime encSignedInput encBits (signed P U f p)
  exact : MarginalCorrect (combined Cf Λ) (distribution P (signed P U f p))
  exact_time : RunsInPolyTime encPoint encOutput (distribution P (signed P U f p))

theorem of_agreement (hcf : 0 < Cf) (hΛ : 1 ≤ Λ) (hf : FaceAgreement D f)
    (hp : PrizeAgreement D U p) (ht : RunsInPolyTime encPoint encBits f)
    (hu : RunsInPolyTime encSignedInput encBits p) :
    Verified (Cf := Cf) (Λ := Λ) U P f p := by
  have hface : FaceCorrect Cf f := by
    intro n m hn G x hx
    cases n with
    | zero => omega
    | succ n =>
      rw [hf G x hx]
      exact D.face_spec hn G x hx
  have hprize : PrizeCorrect (constant Cf Λ / (1/2)^20) p := by
    intro n m hn G x c hx hc
    cases n with
    | zero => omega
    | succ n =>
      rw [hp G x c hx hc]
      exact D.prize_spec U hcf hΛ hn G x c hx hc
  have hk : 0 ≤ Cf + constant Cf Λ / (1/2)^20 := by
    have := constant_pos hcf Λ
    positivity
  obtain ⟨ha,hb,hc,hd⟩ := cost_and_marginals P U hface hprize hk ht hu
  exact ⟨hface,ht,hprize,hu,hb,ha,hd,hc⟩

end ThinTrees.Runtime.Reduction
