module

public import ThinTrees.RuntimePrices
public import ThinTrees.RuntimeIndependence
public import ThinTrees.RuntimeAugment
public import ThinTrees.RuntimeMarginal

@[expose] public section

/-! # The binary reductions of Section 1

The two inputs are the algorithms of Sections 2 and 3 specialized to
the calls of Section 1. The witness for each call is the output encoded
by the specified function. This rules out a time bound for a different
tree or a price vector that never occurs in the computation. -/

namespace ThinTrees.Runtime.Reduction
open Marginal RuntimeMarginal TightSearch DenseLP.Binary
open Turing.MultiTapeTM ComputableInPolyTime

abbrev Face := Point → List Bool
abbrev Prize := SignedInput → List Bool

def FaceCorrect (Cf : ℝ) (face : Face) : Prop :=
  ∀ {n m : ℕ}, 0 < n → ∀ (G : Graph n m) (z : QVector m), real z ∈ G.poly →
    ∃ T ∈ G.faceBases (real z), face (point G z) = maskOf T ∧ G.Thin Cf (real z) T

/-- Only the half-prize case on the independence system of a minimal face
is called by the cost reduction. -/
def PrizeCorrect (Cp : ℝ) (prize : Prize) : Prop :=
  ∀ {n m : ℕ}, 0 < n → ∀ (G : Graph n m) (z p : QVector m),
    real z ∈ G.poly → (∀ i, 0 ≤ p i) →
    ∃ I ∈ independentSets (G.faceBases (real z)), prize (point G z,List.ofFn p) = maskOf I ∧
      cost (real p) (real z) ≤ 2 * cost (real p) (incidence I) ∧ G.Thin Cp (real z) I

variable (P : DenseLP.Machine) (U : CostLP.IntegerCut.EK.UniformProgram)
  (face : Face) (prize : Prize)

def complete (q : SignedInput) : List Bool :=
  augment (independent U) (q.1,face q.1,prize q)

def signed (q : SignedInput) : List Bool :=
  let zp := Blocks.compute P U q
  complete U face prize ((q.1.1,zp.1),zp.2)

variable {face prize} {Cf Cp : ℝ}

theorem complete_time (hf : ComputableInPolyTime face encPoint encBits)
    (hp : ComputableInPolyTime prize encSignedInput encBits) :
    ComputableInPolyTime (complete U face prize) encSignedInput encBits := by
  have hx := fst encPoint encVec
  exact (augment_time (independent_time U)).comp (hx.prod ((hf.comp hx).prod hp))

theorem signed_time (hf : RunsInPolyTime encPoint encBits face)
    (hp : RunsInPolyTime encSignedInput encBits prize) :
    RunsInPolyTime encSignedInput encBits (signed P U face prize) := by
  have hz := runs_iff.mp (Blocks.compute_time P U)
  exact runs_iff.mpr ((complete_time U (runs_iff.mp hf) (runs_iff.mp hp)).comp
    (((fst encPoint encVec).fst'.prod hz.fst').prod hz.snd'))

variable {n m : ℕ} {G : Graph n m} {x : QVector m}

theorem answer (hf : FaceCorrect Cf face) (hp : PrizeCorrect Cp prize) (hK : 0 ≤ Cf + Cp)
    (hn : 0 < n) (hx : real x ∈ G.poly) (c : QVector m) :
    ∃ T, signed P U face prize (point G x,List.ofFn c) = maskOf T ∧
      incidence T ∈ G.good (2*(Cf+Cp)) (real x) ∧
      cost (real c) (incidence T) ≤ cost (real c) (real x) := by
  obtain ⟨z,p,he,hs⟩ := Blocks.compute_spec P U G x c hn hx
  have hm := (CostLP.built (oracle m) hn hx le_rfl).formulation
  have hz := ((hm.exact _).mp hs.primal).1
  obtain ⟨T,hT,het,ht⟩ := hf hn G z hz
  obtain ⟨I,hI,hei,hc,hi⟩ := hp hn G z p hz hs.sign
  let test := ((oracle m).build n G z).1.test Finset.univ
  have htst : ∀ A, test A = true ↔ A ∈ independentSets (G.faceBases (real z)) :=
    (CostLP.built (oracle m) hn hz le_rfl).formulation.independence hn hz
  obtain ⟨hu,hcost,hcut⟩ := CostLP.augmented htst hT hI hs.nonnegative hc ht hi
  refine ⟨CostLP.augment test I T,?_,CostLP.cost_and_cuts hm hx hs hu hcost hK hcut⟩
  refine (congrArg (fun a : Blocks.Pair => complete U face prize ((graph G,a.1),a.2)) he).trans ?_
  change complete U face prize (point G z,List.ofFn p) = _
  simp only [complete,het,hei]
  exact augment_eq (point G z) (g := test) (independent_eq U G z hn hz) T I

theorem signed_spec (hf : FaceCorrect Cf face) (hp : PrizeCorrect Cp prize) (hK : 0 ≤ Cf + Cp) :
    SignedCorrect (2*(Cf+Cp)) (signed P U face prize) := by
  intro n m hn G x hx
  choose r hr using answer P U hf hp hK hn hx
  exact ⟨r,⟨fun c => (hr c).2.1,fun c => (hr c).2.2⟩,fun c => (hr c).1⟩

theorem cost_and_marginals (hf : FaceCorrect Cf face) (hp : PrizeCorrect Cp prize)
    (hK : 0 ≤ Cf + Cp) (hft : RunsInPolyTime encPoint encBits face)
    (hpt : RunsInPolyTime encSignedInput encBits prize) :
    let r := signed P U face prize
    RunsInPolyTime encSignedInput encBits r ∧ SignedCorrect (2*(Cf+Cp)) r ∧
    RunsInPolyTime encPoint encOutput (distribution P r) ∧
      MarginalCorrect (2*(Cf+Cp)) (distribution P r) := by
  have ht := signed_time P U hft hpt
  have hr : SignedCorrect (2*(Cf+Cp)) (signed P U face prize) := signed_spec P U hf hp hK
  exact ⟨ht,hr,signed_to_marginals P ht hr⟩

end ThinTrees.Runtime.Reduction
