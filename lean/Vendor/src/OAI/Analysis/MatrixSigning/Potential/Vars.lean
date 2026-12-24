-- Adapted for this Lean toolchain and module system. See Vendor/README.md.
module

public import Mathlib
public import OAI.Analysis.MatrixSigning.Potential.Hessian
public import OAI.Analysis.MatrixSigning.Matrices.FDerivTightPart
public import OAI.Analysis.MatrixSigning.Optimization.Variables

@[expose] public section

namespace OAI

open Matrix

namespace CurrentKS.Variational
noncomputable section
open CurrentKS.Hermitian Matrix Set
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.Frobenius

variable {d : ℕ}

abbrev Vars (d : ℕ) := CurrentKS.KKT.Variables (PairHilbert d)

def identityPair (d : ℕ) : PairHilbert d := (pairEquiv d).symm (Hermitian.one,Hermitian.one)

def tCoord (d : ℕ) : Vars d →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (PairHilbert d × PairHilbert d)
def uCoord (d : ℕ) : Vars d →L[ℝ] PairHilbert d :=
  (ContinuousLinearMap.fst ℝ (PairHilbert d) (PairHilbert d)).comp
    (ContinuousLinearMap.snd ℝ ℝ (PairHilbert d × PairHilbert d))
def pCoord (d : ℕ) : Vars d →L[ℝ] PairHilbert d :=
  (ContinuousLinearMap.snd ℝ (PairHilbert d) (PairHilbert d)).comp
    (ContinuousLinearMap.snd ℝ ℝ (PairHilbert d × PairHilbert d))
def xCoord (d : ℕ) : Vars d →L[ℝ] H d := (WithLp.fstL 2 ℝ (H d) (H d)).comp (uCoord d)
def yCoord (d : ℕ) : Vars d →L[ℝ] H d := (WithLp.sndL 2 ℝ (H d) (H d)).comp (uCoord d)
def mCoord (d : ℕ) : Vars d →L[ℝ] H d := (WithLp.fstL 2 ℝ (H d) (H d)).comp (pCoord d)
def nCoord (d : ℕ) : Vars d →L[ℝ] H d := (WithLp.sndL 2 ℝ (H d) (H d)).comp (pCoord d)

def kktSystem (ε : ℝ) (S : H d) (η : H d →L[ℝ] H d) (z : Vars d) : Vars d :=
  (inner ℝ (identityPair d) (pCoord d z) - 1,
   (pairEquiv d).symm
    (tCoord d z • (Hermitian.one : H d) - invH (xCoord d z) - S - η (yCoord d z),
     tCoord d z • (Hermitian.one : H d) - invH (yCoord d z) + S - η (xCoord d z)),
   (pairEquiv d).symm
    (sandwich (invH (xCoord d z)) (mCoord d z) - η (nCoord d z) - ε • (Hermitian.one : H d),
     sandwich (invH (yCoord d z)) (nCoord d z) - η (mCoord d z) - ε • (Hermitian.one : H d)))

private lemma inner_comp_deriv {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (a : F) (z : E) (p : E →L[ℝ] F) :
    HasFDerivAt (fun v => inner ℝ a (p v) - 1) ((innerSL ℝ a).comp p) z :=
  ((innerSL ℝ a).hasFDerivAt.comp z p.hasFDerivAt).sub_const 1

private lemma pair_deriv {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (a : (F × F) ≃L[ℝ] G) (z : E) {f g : E → F} {p q : E →L[ℝ] F}
    (h : HasFDerivAt f p z) (k : HasFDerivAt g q z) :
    HasFDerivAt (fun x => a (f x,g x)) (a.toContinuousLinearMap.comp (p.prod q)) z :=
  a.hasFDerivAt.comp z (h.prodMk k)

set_option maxHeartbeats 500000 in
lemma hasFDerivAt_kktSystem (ε : ℝ) (S : H d) (η : H d →L[ℝ] H d) (z : Vars d)
    (hX : xCoord d z ∈ pd d) (hY : yCoord d z ∈ pd d) :
    HasFDerivAt (kktSystem ε S η)
      (CurrentKS.KKT.jacobian (identityPair d)
        (onPairHilbert (linConstraint (xCoord d z) (yCoord d z) η))
        (hessian (xCoord d z) (yCoord d z) (mCoord d z) (nCoord d z))) z := by
  have hr := inner_comp_deriv (identityPair d) z (pCoord d)
  have hfx := hasFDerivAt_tightPart (tCoord d) (xCoord d) (yCoord d) S η z hX
  have hfy := hasFDerivAt_tightPart (tCoord d) (yCoord d) (xCoord d) (-S) η z hY
  have hfu := pair_deriv (pairEquiv d).symm z hfx hfy
  have hgx := hasFDerivAt_stationaryPart (xCoord d) (mCoord d) (nCoord d) ε η z hX
  have hgy := hasFDerivAt_stationaryPart (yCoord d) (nCoord d) (mCoord d) ε η z hY
  have hgp := pair_deriv (pairEquiv d).symm z hgx hgy
  have hf := hr.prodMk (hfu.prodMk hgp)
  simp only [sub_neg_eq_add] at hf
  refine hf.congr_fderiv ?_
  symm
  apply ContinuousLinearMap.ext
  intro v
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · apply (pairEquiv d).injective
      apply Prod.ext
      · change sandwich (invH (xCoord d z)) (xCoord d v) - η (yCoord d v) +
          tCoord d v • (Hermitian.one : H d) =
          tCoord d v • (Hermitian.one : H d) + sandwich (invH (xCoord d z)) (xCoord d v) - η (yCoord d v)
        module
      · change sandwich (invH (yCoord d z)) (yCoord d v) - η (xCoord d v) +
          tCoord d v • (Hermitian.one : H d) =
          tCoord d v • (Hermitian.one : H d) + sandwich (invH (yCoord d z)) (yCoord d v) - η (xCoord d v)
        module
    · rfl

end
end CurrentKS.Variational

end OAI
