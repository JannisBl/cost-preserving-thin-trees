module

public import ThinTrees.KSAdapter
public import OAI.Analysis.MatrixSigning.Main

@[expose] public section

/-! # Linking the polynomial-time matrix signing theorem

The existential theorem supplies a single machine and clock, independent
of dimension and input. Choice fixes that witness for every call. Its
multitape bound comes from the simulation in KSAdapter.
-/

namespace ThinTrees.Discrepancy

theorem polySigning_exists : Nonempty PolySigning :=
  KS.of_stack OAI.CurrentKS.deterministic_rank_one_signing

noncomputable def verifiedSigning : PolySigning :=
  Classical.choice polySigning_exists

theorem rankOneSigning : RankOneSigning :=
  verifiedSigning.matrixSigning.signing

end ThinTrees.Discrepancy
