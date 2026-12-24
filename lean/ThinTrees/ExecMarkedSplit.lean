module

public import ThinTrees.ExecMarked
public import ThinTrees.ExecSitesLoop

@[expose] public section

/-! # Performing the refinement returned by the marked-edge lemma

The first machine either gives the required sum or identifies two shores
in an offending quotient. The second machine takes that answer and the
maintained family with its current strengths. It constructs the two
trimmed quotients and returns the entire updated family. Neither the
original real point nor an encoding of its coordinates is needed. -/

namespace ThinTrees.Runtime.MarkedRun
open Turing.MultiTapeTM ComputableInPolyTime Refined Filter
open CostLP.IntegerCut CostLP.IntegerCut.EK
open ExecSites (Cell family encFamily changeAt)
open Deletion.Visit (found encOut)
open Deletion.Round (ids)

abbrev Context := ℕ × ℕ × List Cell × Deletion.Visit.Out
abbrev encContext := encProd encUnary (encProd encUnary (encProd encFamily encOut))

def state (a : Context) : ExecSites.Trial :=
  (((a.1,[]),List.replicate a.1 0),a.2.1,a.2.2.1,[])

def resolve (U : UniformProgram) (a : Context) :=
  let c := a.2.2.2.headD default
  changeAt U (state a) c.2.1 c.2.2.1 c.2.2.2

theorem resolve_time (U : UniformProgram) :
    RunsInPolyTime encContext encFamily (resolve U) := by
  have h := id' (encIn := encContext)
  have d : ComputableInPolyTime state encContext ExecSites.encTrial :=
    (((unary_to_binary.comp h.fst').prod (const [])).prod (replicate h.fst' (const 0))).prod
      (h.snd'.fst'.prod (h.snd'.snd'.fst'.prod (const [])))
  have c := (headD default (encA := ExecSites.encEvent)).comp h.snd'.snd'.snd'
  exact runs_iff.mpr ((ExecSites.changeAt_time U).comp (d.prod c.snd'))

variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}

def context (A : Refined T) (v : Prices A) (w : Fault A) : Context :=
  (n+1,t,family A v,found w.index.val (ids w.left) (ids w.right))

theorem resolved (U : UniformProgram) (A : Refined T) (v : Prices A)
    (w : Fault A) (h : Gate t) :
    let o := Deletion.Partition.optimizer (A.site w.index).ne t
    let B := v.split edmondsKarp w.index o w.cause h.pos h.large
    resolve U (context A v w) = family B.state B.prices := by
  intro o B
  let p : Point := ((n+1,[]),List.replicate (n+1) 0)
  have hp : vertices p = n+1 := by simp [p,vertices]
  exact ExecSites.changeAt_general U A v w.index p [] hp o rfl w.cause h

/-- For all sufficiently large packings, the answer at the reported
quotient is exactly the prescribed split into a trimmed inner quotient
and its trimmed contraction, with their updated strength bounds. -/
def Refines (f : Context → List Cell) : Prop :=
  ∀ᶠ t : ℕ in atTop, ∃ h : Gate t,
    ∀ {n m : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
      (A : Refined T) (v : Prices A) (w : Fault A),
      let o := Deletion.Partition.optimizer (A.site w.index).ne t
      let B := v.split edmondsKarp w.index o w.cause h.pos h.large
      B.state.q = A.q + 1 ∧ f (context A v w) = family B.state B.prices

theorem with_refinement :
    ∃ (detect : Input → Answer) (splitter : Context → List Cell),
      RunsInPolyTime encInput encAnswer detect ∧ Specification detect ∧
      RunsInPolyTime encContext encFamily splitter ∧ Refines splitter := by
  obtain ⟨f,hf,hs⟩ := machine
  obtain ⟨U⟩ := uniform
  refine ⟨f,resolve U,hf,hs,resolve_time U,?_⟩
  unfold Refines
  filter_upwards [favorable] with t ht
  refine ⟨ht.gate, ?_⟩
  intro n m G x T A v w o B
  exact ⟨B.count, resolved U A v w ht.gate⟩

end ThinTrees.Runtime.MarkedRun
