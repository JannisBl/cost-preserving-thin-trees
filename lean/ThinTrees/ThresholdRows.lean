module

public import ThinTrees.ThresholdEvaluation
public import ThinTrees.RationalPSD

@[expose] public section

/-! The explicit tests at a midpoint query. Each row gives an affine
functional nonnegative on the exact feasible set. Quadratic constraints
are linearized at the query. For a PSD constraint we use the vector
returned by symmetric elimination, or zero for a passing test. -/

noncomputable section
namespace ThinTrees.Threshold
open Matrix Midpoint Midpoint.Program
open scoped Classical

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
inductive Row (E G D : Type) where
  | nn (i j : E × Bool)
  | tri (i j k : E × Bool)
  | diameter (i j : E × Bool)
  | lower (e : E)
  | prize (e : E)
  | edge (e : E)
  | subN (a : G) (i j : E × Bool)
  | subT (a : G) (i j k : E × Bool)
  | resN (a : G) (i j : E × Bool)
  | resT (a : G) (i j k : E × Bool)
  | uLo (a : G)
  | uHi (a : G)
  | cLo (a : G)
  | cHi (a : G)
  | qc (a : G)
  | psi (a : G)
  | own (a : G)
  | bessel (a : G)
  | tangent (a b : G) (e : E)
  | psd (d : D)
  | kernel (d : D) (i j : E × Bool)
  | score (d : D) (e : E)
  | target
  deriving Fintype

variable {E G D : Type} [Fintype E] [DecidableEq E]

def witness (x : Chart.K E G D → ℚ) (d : D) :=
  (RationalPSD.test (Chart.project (Chart.Kidx d) 1 x)).getD 0

def value (P : Program (E × Bool) E G D) (σ : E → ℝ) (U : Finset E)
    (β : ℚ) (x : Chart.K E G D → ℚ) (r : Row E G D)
    (Y : Point (E × Bool) E G D) : ℝ :=
  let X := Chart.decode P σ U (Chart.cast x)
  match r with
  | .nn i j => Y.N i j
  | .tri i j k => Y.N i j + Y.N j k - Y.N i k
  | .diameter i j => 2 - Y.N i j
  | .lower e => Y.s e
  | .prize e => P.p e - Y.s e
  | .edge e => P.read Y.N e - Y.s e
  | .subN a i j => Y.D a i j
  | .subT a i j k => Y.D a i j + Y.D a j k - Y.D a i k
  | .resN a i j => (Y.N - Y.D a) i j
  | .resT a i j k => (Y.N - Y.D a) i j + (Y.N - Y.D a) j k - (Y.N - Y.D a) i k
  | .uLo a => Y.u a
  | .uHi a => P.A - Y.u a
  | .cLo a => Y.c a
  | .cHi a => P.A - Y.c a
  | .qc a => P.read Y.N (P.edge a)/2 - P.q a * Y.c a
  | .psi a => P.read Y.N (P.edge a) - P.psi Y a
  | .own a => P.q a * Y.r a (P.edge a) - (2 * Y.s (P.edge a) - P.read Y.N (P.edge a))
  | .bessel a => P.besselPlane U X a Y
  | .tangent a b e => if P.edge a ≠ P.edge b then P.tangentPlane X a b e Y else 0
  | .psd d => Chart.cast (witness x d) ⬝ᵥ Y.K d *ᵥ Chart.cast (witness x d)
  | .kernel d i j => if i ≠ j then P.t d * Y.N i j - (1 - Y.K d i j) else 0
  | .score d e => if P.t d * P.p e ≤ P.ε then
      Y.z d e - P.t d * ((2 - P.ε / 2) * Y.s e - P.read Y.N e) else 0
  | .target => P.objective Y.N Y.s - β

end ThinTrees.Threshold
