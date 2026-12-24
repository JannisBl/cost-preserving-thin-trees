module

public import ThinTrees.RuntimeLP
public import ThinTrees.DenseBasic
public import ThinTrees.RuntimeEllipsoidStep
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds

@[expose] public section

/-! # Obtaining a basic optimum in an explicit coordinate order

The second copy of a row is reversed precisely when the last primal
solution makes it tight. Only this mask is passed to the next LP.
The primary and secondary solves all use the same binary machine.
-/

namespace ThinTrees.DenseLP.Binary

variable {I J : Type}

def table (is : List I) (js : List J) (A : Matrix I J ℚ) (b : I → ℚ) (c : J → ℚ) :
    Instance := (is.map (fun i => js.map (A i)), is.map b, js.map c)

def negate (xs : List ℚ) := xs.map Neg.neg

def flags (z : Instance) (u : List ℚ) :=
  (z.1.zip z.2.1).map fun p => decide (RuntimeEllipsoid.dot p.1 u = p.2)

def augmented (z : Instance) (h : List Bool) (c : List ℚ) : Instance :=
  (z.1 ++ (z.1.zip h).map (fun p => if p.2 then negate p.1 else p.1),
   z.2.1 ++ (z.2.1.zip h).map (fun p => if p.2 then -p.1 else p.1), c)

def costs (n : ℕ) :=
  (List.range n).map fun j => (List.range n).map fun k => if k = j then (-1 : ℚ) else 0

def first (P : Machine) (z : Instance) := (solve P (z.1,z.2.1,negate z.2.2)).1

def refinePoint (P : Machine) (z : Instance) (u c : List ℚ) :=
  (solve P (augmented z (flags z u) c)).1

def basic (P : Machine) (z : Instance) :=
  (costs z.2.2.length).foldl (refinePoint P z) (first P z)

end ThinTrees.DenseLP.Binary
