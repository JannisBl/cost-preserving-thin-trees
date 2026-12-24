module

public import specialized_le_solomon.Main
public import ThinTrees.ExecAdaptive
public import ThinTrees.ProgramHalving
public import OAI.Optimization.LinearProgramming.Optimization

@[expose] public section

/-! # Deterministic halving with the verified LP implementation -/

namespace ThinTrees.ExecAdaptive
open Turing.MultiTapeTM

/-- The move supplier may use all past answers. Its choices are excluded
from the time bound. The spanner is supplied by `LS.lightSpanner`. -/
theorem machine :
    ∃ M : DenseLP.Machine, Costed M ∧
      Runtime.RunsInPolyTime encRecord encBits (run M) ∧ Specification M := by
  obtain ⟨M⟩ := DenseLP.machine_of_optimization
    OAI.Optimization.LinearProgramming.strongly_polynomial_optimization
  exact ⟨M,half M LS.lightSpanner.input⟩

/-- Lemma 3.1 with one prize threshold for real inputs and for the
deterministic machine on rational inputs. Raising either threshold
leaves the cut guarantee at every positive integer unchanged. -/
theorem machine_and_halving :
    ∃ (Λ₀ : ℕ) (M : DenseLP.Machine), 1 ≤ Λ₀ ∧
      (∀ Λ : ℕ, 1 ≤ Λ → HalvingAt Λ Λ₀) ∧ Costed M ∧
      Runtime.RunsInPolyTime encRecord encBits (run M) ∧ SpecificationAt M Λ₀ := by
  obtain ⟨r,hr,hreal⟩ := halving_of_spanner LS.lightSpanner.input
  obtain ⟨M,hcost,htime,q,_,hm⟩ := machine
  refine ⟨max r q,M,hr.trans (le_max_left _ _),?_,hcost,htime,?_⟩
  · intro Λ hΛ m O hO l hl p hp hpo ε he hu ok moves
    obtain ⟨R,J,hR,hok,hJ,hpr,hcut⟩ := hreal Λ hΛ O hO l hl p hp hpo ε he hu ok moves
    exact ⟨R,J,hR,hok,hJ,fun h => hpr ((le_max_left r q).trans h),hcut⟩
  · intro m b n O l p ε hi hp hn
    obtain ⟨hs,hrsp,hmoves,hpath⟩ := hm hi hp hn
    refine ⟨hs,hrsp,hmoves,?_⟩
    intro L R path
    obtain ⟨hlen,hsize,hR,J,hJ,hclose,hrun,hpr,hcut⟩ := hpath L R path
    exact ⟨hlen,hsize,hR,J,hJ,hclose,hrun,fun h => hpr ((le_max_right r q).trans h),hcut⟩

end ThinTrees.ExecAdaptive
