module

public import ThinTrees.ExecTemplateAddress
public import ThinTrees.ExecTemplateForm

@[expose] public section

/-! # Instantiating the threshold inequalities

All summations below are over generated lists. The chart is fixed
before the sign loop starts. A sign-dependent row stores its free,
positive and negative versions, and a Bessel row one piece per edge. -/

namespace ThinTrees.ExecTemplate
open ThinTrees.Runtime Runtime.Halving RuntimeThreshold Marginal
open Midpoint Midpoint.Program RuntimeEntropy.ChartOrder
open RuntimeEllipsoid (vector)

local infixl:65 " -ₚ " => minus
local infixl:70 " *ₚ " => times

def fixed (t : Expr) : Template := ((false,t,[],[]),[])
def dynamicRow (x : Form) (i : ℕ) (t : Bool → ℚ → Expr) : Template :=
  ((false,[],[],[]),[(label x i,t true (-1),t false 1,t false (-1))])

def A (x : Form) := 4 / (eps x)^2
def Z (x : Form) (a i j : ℕ) := N x i j -ₚ B x a i j
def gap (x : Form) (i : ℕ) := N x i (count x + i)
def dist (x : Form) (a i : ℕ) := B x a i (count x + i)
def cross (x : Form) (l i : ℕ) := K x l i (count x + i)
def psi (x : Form) (a : ℕ) := lit (value x a) *ₚ v x a ++ dist x a (owner x a)
def sq (a b : Expr) := lit 2 *ₚ a *ₚ b -ₚ a *ₚ a
def rvar (x : Form) (c : Bool) (a i : ℕ) (f : Bool) (q : ℚ) :=
  if f then rv x c a i else lit q *ₚ u x c a

def ownExpr (x : Form) (a : ℕ) (f : Bool) (q : ℚ) :=
  let i := owner x a
  lit (value x a) *ₚ rvar x false a i f q -ₚ (lit 2 *ₚ s x i -ₚ gap x i)

def besselExpr (x : Form) (a : ℕ) :=
  lit (2*A x) *ₚ v x a -ₚ sq (u x true a) (u x false a) -ₚ ([] *ₚ lit (2⁻¹))

def besselPiece (x : Form) (a i : ℕ) : Piece :=
  (label x i,lit (-(2:ℚ)⁻¹) *ₚ sq (rv x true a i) (rv x false a i),[],[])

def tangentExpr (x : Form) (a b i : ℕ) (f : Bool) (q : ℚ) :=
  let w := fun c => rvar x c a i f q -ₚ rvar x c b i f q
  if owner x a ≠ owner x b then
    (lit (value x b) *ₚ v x a ++ dist x a (owner x b)) -ₚ psi x b -ₚ
      lit (value x b/(2*A x)) *ₚ sq (w true) (w false)
  else lit 0

def scoreExpr (x : Form) (l i : ℕ) (f : Bool) (q : ℚ) :=
  let z := if f then zv x l i else lit q *ₚ (lit 1 -ₚ cross x l i)
  if scale x l * prize x i ≤ eps x then
    z -ₚ lit (scale x l) *ₚ (lit (2-eps x/2) *ₚ s x i -ₚ gap x i)
  else lit 0

def targetExpr (x : Form) :=
  let t := List.range (count x)
  let edges := (path x).flatMap fun ij => N x (endpoint x ij.1) (endpoint x ij.2)
  t.flatMap (s x) -ₚ lit (1/2 + eps x) *ₚ t.flatMap (gap x) -ₚ
    lit (coeff x) *ₚ edges -ₚ variableAt (true,false,0)

def makeNn (x : Form) (i j : ℕ) : Template :=
  fixed (N x i j)

def makeTri (x : Form) (i j k : ℕ) : Template :=
  fixed ((N x i j ++ N x j k) -ₚ N x i k)

def makeDiameter (x : Form) (i j : ℕ) : Template :=
  fixed (lit 2 -ₚ N x i j)

def makeLower (x : Form) (w : ℕ) : Template :=
  fixed (s x w)

def makePrize (x : Form) (w : ℕ) : Template :=
  fixed (lit (prize x w) -ₚ s x w)

def makeEdge (x : Form) (w : ℕ) : Template :=
  fixed (gap x w -ₚ s x w)

def makeSubN (x : Form) (a i j : ℕ) : Template :=
  fixed (B x a i j)

def makeSubT (x : Form) (a i j k : ℕ) : Template :=
  fixed ((B x a i j ++ B x a j k) -ₚ B x a i k)

def makeResN (x : Form) (a i j : ℕ) : Template :=
  fixed (Z x a i j)

def makeResT (x : Form) (a i j k : ℕ) : Template :=
  fixed ((Z x a i j ++ Z x a j k) -ₚ Z x a i k)

def makeULo (x : Form) (a : ℕ) : Template :=
  fixed (u x false a)

def makeUHi (x : Form) (a : ℕ) : Template :=
  fixed (lit (A x) -ₚ u x false a)

def makeCLo (x : Form) (a : ℕ) : Template :=
  fixed (v x a)

def makeCHi (x : Form) (a : ℕ) : Template :=
  fixed (lit (A x) -ₚ v x a)

def makeQc (x : Form) (a : ℕ) : Template :=
  fixed (gap x (owner x a) *ₚ lit (2⁻¹) -ₚ lit (value x a) *ₚ v x a)

def makePsi (x : Form) (a : ℕ) : Template :=
  fixed (gap x (owner x a) -ₚ psi x a)

def makeOwn (x : Form) (a : ℕ) : Template :=
  dynamicRow x (owner x a) (ownExpr x a)

def makeBessel (x : Form) (a : ℕ) : Template :=
  ((false,besselExpr x a,[],[]),(List.range (count x)).map (besselPiece x a))

def makeTangent (x : Form) (a b w : ℕ) : Template :=
  dynamicRow x w (tangentExpr x a b w)

def makePsd (x : Form) (l : ℕ) : Template :=
  ((true,[],RuntimeEntropy.layout (count x) (grids x) l),[])

def makeKernel (x : Form) (l i j : ℕ) : Template :=
  fixed (if i ≠ j then lit (scale x l) *ₚ N x i j -ₚ (lit 1 -ₚ K x l i j) else lit 0)

def makeScore (x : Form) (l w : ℕ) : Template :=
  dynamicRow x w (scoreExpr x l w)

def makeTarget (x : Form) : Template :=
  fixed (targetExpr x)

end ThinTrees.ExecTemplate
