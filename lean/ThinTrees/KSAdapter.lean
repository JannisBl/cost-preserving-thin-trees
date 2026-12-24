module

public import ThinTrees.KSEncode
public import ThinTrees.KSBound
public import ThinTrees.KSStack

@[expose] public section

/-! # A deterministic rational signing procedure from the OpenAI machine

Simulate the same finite-control machine for its entire polynomial clock.
The simulation and the encoding are total on arbitrary lists. Correctness
is needed only for rational symmetric matrices of rank at most one.
An empty list carries no dimension, so we answer it directly.
-/

namespace ThinTrees.Discrepancy.KS
open Turing.MultiTapeTM ComputableInPolyTime

def run (M : OAI.CurrentKS.Machine) (C degree : ℕ) (x : SigningData.Input) : List Bool :=
  if x.length == 0 then [] else
    let bits := encode x
    (M.run bits (C * (bits.length + 1)^degree)).stacks M.outputStack

theorem run_time (M : OAI.CurrentKS.Machine) (C degree : ℕ) :
    ComputableInPolyTime (run M C degree) SigningData.encInput encBits :=
  (unary_beq (length_list _) (const 0)).ite (const [])
    ((KSStack.run_time M C degree).comp encode_time)

theorem of_stack (h : OAI.CurrentKS.DeterministicRankOneSigning) :
    Nonempty PolySigning := by
  obtain ⟨M,C,degree,_,hspec⟩ := h
  refine ⟨run M C degree, ?_, run_time M C degree⟩
  intro s d H hs hr
  by_cases h : s = 0
  · subst s
    simp only [run, SigningData.matrices, List.length_ofFn, beq_self_eq_true, ite_true,
      List.length_nil, true_and]
    intro σ hσ _ y
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Matrix.zero_mulVec, dotProduct_zero,
      abs_zero]
    exact mul_nonneg (by positivity) (dot_nn y)
  · have he : run M C degree (SigningData.matrices H) =
        (M.run (input H).encode (C * ((input H).length + 1)^degree)).stacks M.outputStack := by
      have hl : (SigningData.matrices H).length = s := List.length_ofFn
      simp only [run, hl, beq_iff_eq, h, ite_false, encode_spec H (Nat.pos_of_ne_zero h),
        OAI.CurrentKS.Input.length]
    rw [he]
    exact bound H hs hr (hspec (input H) (admissible H hs hr)).2

end ThinTrees.Discrepancy.KS
