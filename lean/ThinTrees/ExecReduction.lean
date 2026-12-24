module

public import ThinTrees.ExecIncrement
public import ThinTrees.ExecCompiled

@[expose] public section

/-! # From face rounding to signed cost and exact marginals

The face algorithm is called on the original point and on the new
fractional optima. On a valid input, recover its output from the mask.
Use this very same tree for the endpoint tour and in the augmentation
step. All numerical subroutines of the prize machine are fixed here. -/

namespace ThinTrees.Runtime.ExecPrize
open Marginal PrizeAlgorithm Turing.MultiTapeTM RuntimeMarginal
open Reduction (Face FaceCorrect Components Verified)

variable (U : CostLP.IntegerCut.EK.UniformProgram) (M : DenseLP.Machine)

def search (f : Face) :=
  PrizeSearch.run U f (PrizeIncrement.increments (run U M ExecTemplate.build))

theorem search_time {f : Face} (ht : RunsInPolyTime encPoint encBits f) :
    RunsInPolyTime encSignedInput encBits (search U M f) :=
  PrizeSearch.run_time U f _ ht
    (PrizeIncrement.increments_time (run_time U M _ ExecTemplate.build_time))

variable {Cf : ℝ} {f : Face}

noncomputable def tree (hf : FaceCorrect Cf f) (n m : ℕ) (G : Graph (n+1) m) :
    FaceRoutine G Cf := by
  classical
  let T (z : QVector m) :=
    if hz : real z ∈ G.poly then (hf (Nat.succ_pos n) G z hz).choose else ∅
  refine ⟨T,?_⟩
  intro z hz
  have h := (hf (Nat.succ_pos n) G z hz).choose_spec
  simp only [T,dite_eq_left hz]
  exact ⟨h.1,h.2.2⟩

theorem face_agrees (hf : FaceCorrect Cf f) {Λ : ℕ} (A : ∀ m, Half m Λ) :
    Reduction.FaceAgreement (⟨A,tree hf⟩ : Components Cf Λ) f := by
  intro n m G x hx
  change f (point G x) = Reduction.unpack (fun n m G x _ => (tree hf n m G).run x)
    (point G x,List.ofFn x)
  rw [Reduction.unpack_eq]
  simp only [tree,dite_eq_left hx]
  exact (hf (Nat.succ_pos n) G x hx).choose_spec.2.1

/-- The constant is independent of the face algorithm. The runtime
conclusions are for the functions that return the certified outputs. -/
theorem reduction (ls : LightSpanner) :
    ∃ Λ : ℕ, 1 ≤ Λ ∧ ∀ {Cf : ℝ} {f : Face}, 0 < Cf →
      FaceCorrect Cf f → RunsInPolyTime encPoint encBits f →
      Verified (Cf := Cf) (Λ := Λ) U M f (search U M f) := by
  obtain ⟨Λ,hΛ,hA⟩ := explicit_half M ls
  choose A _ hplan using hA
  refine ⟨Λ,hΛ,?_⟩
  intro Cf f hCf hf ht
  let D : Components Cf Λ := ⟨A,tree hf⟩
  have ha : Reduction.FaceAgreement D f := face_agrees hf A
  have hi : PrizeIncrement.Implements U D (run U M ExecTemplate.build) := agreement U M _ D hplan (compiles M)
  exact Reduction.of_agreement D U M _ _ hCf hΛ ha
    (PrizeSearch.agreement U D _ _ ha (PrizeIncrement.agreement hi)) ht (search_time U M ht)

end ThinTrees.Runtime.ExecPrize
