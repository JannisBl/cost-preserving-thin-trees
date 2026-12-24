module

public import ThinTrees.ExecOpt
public import ThinTrees.Radical
public import OAI.Optimization.LinearProgramming.Optimization

@[expose] public section

/-! # Lemma 3.6 with a logarithmic precision parameter

For an arbitrary positive real tolerance ν, specifying ⌈log₂(1/ν)⌉
bits (truncated at zero) suffices. There is no need for an encoding of
the real number ν or an oracle giving the presentation of the program.
The numerical data themselves, including Λ, use binary encodings. -/

namespace ThinTrees.Runtime.ExecPrize
open Marginal PrizeAlgorithm Turing.MultiTapeTM ComputableInPolyTime
open PrizeWalk (token)

abbrev BitTask := Input × Decision.Masks × ℕ
abbrev encBitTask := encProd encInput (encProd Decision.encMasks encUnary)

def optBits (M : DenseLP.Machine) (x : BitTask) :=
  opt M (x.1,x.2.1,(1/2)^x.2.2)

theorem optBits_time (M : DenseLP.Machine) : RunsInPolyTime encBitTask encRat (optBits M) := by
  have h := id' (encIn := encBitTask)
  exact runs_iff.mpr ((opt_time M).comp
    (h.fst'.prod (h.snd'.fst'.prod (rat_pow' (const (1/2)) h.snd'.snd'))))

theorem bit_length (x : Input) (a : Decision.Masks) (k : ℕ) :
    (encBitTask (x,a,k)).length =
      2*(encInput x).length + 2*(Decision.encMasks a).length + k + 2 := by
  simp only [encBitTask,length_encProd,encUnary_apply,List.length_replicate]
  omega

def ValueSpec (f : BitTask → ℚ) : Prop :=
  ∀ {m b : ℕ} {O : Label m} {l : List (Ends m)} {p : QVector m} {ε : ℚ}
    (h : Inputs b O l p ε) (U S : Label m) (ν : ℝ), 0 < ν →
    |(f ((b,maskOf O,l.map token,List.ofFn p,ε,⌈ε⁻¹⌉₊),(maskOf U,maskOf S),Frame.bitsFor ν) : ℝ) -
      (model h).value (Midpoint.signs O S) (Midpoint.free O U)| ≤ ν

theorem precise (M : DenseLP.Machine) : ValueSpec (optBits M) := by
  intro m b O l p ε hi U S ν hν
  have h := opt_correct M hi (Nat.le_ceil _) U S
    (show 0 < (1/2:ℚ)^Frame.bitsFor ν by positivity)
  exact h.trans (by push_cast; exact Frame.bitsFor_spec hν)

theorem opt_machine : ∃ f, RunsInPolyTime encBitTask encRat f ∧ ValueSpec f := by
  obtain ⟨M⟩ := DenseLP.machine_of_optimization
    OAI.Optimization.LinearProgramming.strongly_polynomial_optimization
  exact ⟨optBits M,optBits_time M,precise M⟩

end ThinTrees.Runtime.ExecPrize
