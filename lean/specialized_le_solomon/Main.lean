module

public import specialized_le_solomon.Step
public import specialized_le_solomon.Assembly

@[expose] public section

/-! Le and Solomon, Theorem 1.10(2), specialized to the oracle returning
all distinct source edges. The proof is for the exact network predicate
used by the manuscript and is independent of the signing proof. -/
namespace ThinTrees.LS

theorem lightSpanner : ThinTrees.LightSpanner := of_scale scaleProof

end ThinTrees.LS
