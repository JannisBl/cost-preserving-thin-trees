module

public import ThinTrees.LibraryAlgorithms
public import ThinTrees.RuntimeBridge
public import ThinTrees.RuntimeTerminalSolution
public import ThinTrees.RuntimeEntropyDynamic
public import ThinTrees.RuntimeInitial
public import ThinTrees.RuntimeDeletionBins
public import ThinTrees.RuntimeRepackSigning
public import ThinTrees.RuntimeFace
public import ThinTrees.RuntimeMoveLoop
public import ThinTrees.RuntimePrizeIncrement
public import ThinTrees.LibraryQueries

@[expose] public section

/-! # Machine bounds and the existing mathematical algorithms

All solvers are shared across input sizes. 'Linked' identifies the
face procedure and prize search for the mathematical conclusions.
'assemble' connects the controllers on feasible inputs. -/

namespace ThinTrees.Runtime
open Turing.MultiTapeTM Marginal PrizeAlgorithm RuntimeMarginal
open Reduction CostLP.IntegerCut.EK

variable {Cf : ℝ} {Λ : ℕ}

def Linked (R : OptimizationRoutines) (S : Discrepancy.PolySigning) (D : Components Cf Λ) : Prop :=
  (∀ m, (D.half m).queries = (R.prize m).queries ∧ (D.half m).run = (R.prize m).run) ∧
  ∀ {n m} (G : Graph (n+1) m) (x : QVector m) (hx : real x ∈ G.poly),
    (D.tree n m G).run x = ((R.procedures S.matrixSigning G).evaluate hx).1

theorem linked_of_runs {R : OptimizationRoutines} {S : Discrepancy.PolySigning} {s d : ℕ}
    (h : R.Runs S.matrixSigning Cf Λ s d) : ∃ D : Components Cf Λ, Linked R S D := by
  choose A ha hb hall using h
  have ht (n m : ℕ) (G : Graph (n+1) m) : ∃ F : FaceRoutine G Cf,
      ∀ x (hx : real x ∈ G.poly),
        F.run x = ((R.procedures S.matrixSigning G).evaluate hx).1 := by
    obtain ⟨F,hF⟩ := hall m G
    exact ⟨F,fun x hx => (hF.face x hx).1⟩
  choose T hT using ht
  exact ⟨⟨A,T⟩,fun m => ⟨ha m,hb m⟩,fun G => hT _ _ G⟩

/-- Every field gives a multitape machine with a uniform polynomial
bound on time and space in its own input encoding. -/
structure Machines (P : DenseLP.Machine) (U : UniformProgram) (S : Discrepancy.PolySigning) : Prop where
  lp : RunsInPolyTime DenseLP.Binary.encInstance DenseLP.Binary.encAnswer (DenseLP.Binary.solve P)
  basic : RunsInPolyTime DenseLP.Binary.encInstance DenseLP.Binary.encVec (DenseLP.Binary.basic P)
  cut : RunsInPolyTime Binary.encInstance Binary.encAnswer (Binary.solve U)
  product : RunsInPolyTime encPoint TightSearch.encLeaves (TightSearch.factors U)
  prices : RunsInPolyTime encSignedInput DenseLP.Binary.encAnswer (Blocks.compute P U)
  oracle : RunsInPolyTime (encProd encPoint encBits) encBool (TightSearch.independent U)
  extend : RunsInPolyTime encAugment encBits (augment (TightSearch.independent U))
  demand : RunsInPolyTime Deletion.encInput Deletion.encOutput (Deletion.scan P)
  refinement : RunsInPolyTime Deletion.encInput Deletion.Round.encShores (Deletion.Round.check P)
  menu : RunsInPolyTime Deletion.Visit.encInput Deletion.Visit.encOut (Deletion.Visit.run P)
  copies : RunsInPolyTime encPoint (encList Copies.encKeys) (LayoutData.generate U)
  initial : RunsInPolyTime encPoint (encList encBits) (InitialPacking.run U)
  repack : RunsInPolyTime Repacking.encSigned (encList encBits) (Repacking.signed U S)
  rank : RunsInPolyTime Rank.encFit encBool (Rank.feasible U)
  determinant : RunsInPolyTime RuntimeDet.encMat encRat (RuntimeDet.determinant P)
  inverse : RunsInPolyTime RuntimeDet.encMat RuntimeDet.encMat (RuntimeDet.inverseCols P)
  psd : RunsInPolyTime RuntimeDet.encMat RuntimeDet.encMat (RuntimePSD.check P)
  threshold : RunsInPolyTime RuntimeThreshold.encInput encBool (RuntimeThreshold.decideThreshold P)
  estimate : RunsInPolyTime RuntimeThreshold.encDynamic encRat (RuntimeThreshold.moveEstimate P)
  decisions : RunsInPolyTime Decision.encContext encBits (Decision.run U P)
  fallback : RunsInPolyTime encSignedInput encBits (PrizeSearch.fallback U)
  walk : RunsInPolyTime (encProd encGraphData encBits) (encList encNat) PrizeWalk.walk
  terminal : RunsInPolyTime RuntimeTerminal.encInput RuntimeEllipsoid.encVec (RuntimeTerminal.compute P)

theorem machines (P : DenseLP.Machine) (U : UniformProgram) (S : Discrepancy.PolySigning) :
    Machines P U S :=
  ⟨(DenseLP.Binary.optimization P).1,runs_iff.mpr (DenseLP.Binary.basic_time P),
   (Binary.minimum_cut U).1,(TightSearch.product_search U).1,Blocks.compute_time P U,
   (TightSearch.independence_oracle U).1,runs_iff.mpr (augment_time (TightSearch.independent_time U)),
   runs_iff.mpr (Deletion.scan_time P),runs_iff.mpr (Deletion.Round.check_time P),
   runs_iff.mpr (Deletion.Visit.run_time P),
   LayoutData.generate_time U,(InitialPacking.initial_packing U).1,runs_iff.mpr (Repacking.signed_time U S),
   runs_iff.mpr (Rank.feasible_time U),
   runs_iff.mpr (RuntimeDet.determinant_time P),runs_iff.mpr (RuntimeDet.inverseCols_time P),
   RuntimePSD.check_time P,runs_iff.mpr (RuntimeThreshold.decideThreshold_time P),
   runs_iff.mpr (RuntimeThreshold.moveEstimate_time P),Decision.run_time U P,
   runs_iff.mpr (PrizeSearch.fallback_time U),runs_iff.mpr PrizeWalk.walk_time,
   RuntimeTerminal.compute_time P⟩

/-- What remains to implement at the two controller boundaries. -/
theorem assemble (P : DenseLP.Machine) (U : UniformProgram) (S : Discrepancy.PolySigning)
    (D : Components Cf Λ) (hcf : 0 < Cf) (hΛ : 1 ≤ Λ)
    (hl : Linked (Library.routines verifiedNumerical P) S D)
    (gen : Runtime.Face.Generator) (a : PrizeIncrement.Machine)
    (hf : Runtime.Face.Fast gen)
    (hg : Runtime.Face.Generates (Library.routines verifiedNumerical P) S gen)
    (ha : ComputableInPolyTime a PrizeIncrement.encRequest encBits)
    (hi : PrizeIncrement.Implements U D a) :
    let f := Runtime.Face.run U S gen
    Verified (Cf := Cf) (Λ := Λ) U P f (PrizeSearch.run U f (PrizeIncrement.increments a)) := by
  obtain ⟨hft,hfe⟩ := Runtime.Face.controller U S (Library.routines verifiedNumerical P)
    gen D rfl (fun _ _ _ _ _ _ _ => rfl) hl.2 hf hg
  exact of_agreement D U P _ _ hcf hΛ hfe
    (PrizeSearch.agreement U D _ _ hfe (PrizeIncrement.agreement hi)) hft
    (PrizeSearch.run_time U _ _ hft (PrizeIncrement.increments_time ha))

end ThinTrees.Runtime
