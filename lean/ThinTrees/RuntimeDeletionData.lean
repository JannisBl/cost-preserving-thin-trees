module

public import ThinTrees.RuntimeLeaf
public import ThinTrees.DenseDemand
public import ThinTrees.DemandSearch

@[expose] public section

/-! # The LP for one demand test, including the single-site deletions

Input lists give the endpoints of each edge of the quotient, its
assigned tail, and the two marked records per demand. A deletion
switches the affected tails before the normalization row is made.
All indices and the forest count are unary, all LP arithmetic is
performed on binary rationals.
-/

namespace ThinTrees.Runtime.Deletion
open Site Site.Demand
open Turing.MultiTapeTM ComputableInPolyTime

abbrev Input := ℕ × ℕ × List (ℕ × ℕ) × List ℕ × List (ℕ × ℕ)
abbrev encPairs := encList LeafLP.encPair
abbrev encIds := encList encUnary
abbrev encInput := encProd encUnary (encProd encUnary (encProd encPairs (encProd encIds encPairs)))

abbrev Code := ℕ × ℕ × ℕ
abbrev encCode := LeafLP.encSlot
abbrev encCodes := encList encCode
abbrev Sparse := List Code × List Code × Bool × Bool
abbrev encSparse := encProd encCodes (encProd encCodes (encProd encBool encBool))

variable {n m N t : ℕ} {P : Site n m}

def input (M : Demand P N) (A : Tails P t) : Input :=
  (P.rank+1,t,List.ofFn fun e => ((P.H.src e).val,(P.H.dst e).val),
    List.ofFn fun e => (A.tail e).val,
    List.ofFn fun i => ((M.record (i,true)).val,(M.record (i,false)).val))

noncomputable def deleted (D : Deleted P) := D.toList.map Fin.val

def removed (D : List ℕ) (i : ℕ) : Bool := decide (D.count i ≠ 0)

def live (D : List ℕ) (p : ℕ × ℕ) : Bool := !(removed D p.1 || removed D p.2)

def switch (x : Input) (D : List ℕ) (e : ℕ) :=
  let a := x.2.2.2.1.getD e 0
  let p := x.2.2.1.getD e (0,0)
  if removed D a then (if removed D p.1 then p.2 else p.1) else a

def dist (i j : ℕ) : Code := (0,i,j)
def link (e : ℕ) : Code := (1,e,0)
def penalty (i : ℕ) : Code := (2,i,0)

def columns (r e : ℕ) : List Code :=
  let vs := List.range r
  (vs.product vs).map (fun p => dist p.1 p.2) ++
    ((List.range e).map link ++ vs.map penalty)

def prices (x : Input) (D : List ℕ) : List ℚ :=
  let vs := List.range x.1
  (vs.product vs).map (fun _ => (0:ℚ)) ++
    (x.2.2.1.map (fun p => if live D p then (1:ℚ) else 0) ++
      vs.map (fun i => if removed D i then (0:ℚ) else x.2.1))

def emptyRow : Sparse := ([],[],true,false)
def diagonal (i : ℕ) : Sparse := ([dist i i],[],true,false)
def symmetry (p : ℕ × ℕ) : Sparse := ([dist p.1 p.2],[dist p.2 p.1],true,false)
def triangle (p : ℕ × ℕ × ℕ) : Sparse :=
  ([dist p.1 p.2.2],[dist p.1 p.2.1,dist p.2.1 p.2.2],false,false)
def zero (D : List ℕ) (i : ℕ) : Sparse :=
  if D.length ≠ 0 then ([penalty i],[],true,false) else emptyRow

def connection (x : Input) (D : List ℕ) (e : ℕ) : Sparse :=
  let p := x.2.2.1.getD e (0,0)
  let d := dist p.1 p.2
  if live D p then
    ([d,d],[link e,link e,penalty p.1,penalty p.2],false,false)
  else emptyRow

def normalization (x : Input) (D : List ℕ) : Sparse :=
  (x.2.2.2.2.map fun p => dist (switch x D p.1) (switch x D p.2),[],true,true)

def rows (x : Input) (D : List ℕ) : List Sparse :=
  let vs := List.range x.1
  let es := List.range x.2.2.1.length
  let ps := vs.product vs
  vs.map diagonal ++ (ps.map symmetry ++ ((vs.product ps).map triangle ++
    (vs.map (zero D) ++ (es.map (connection x D) ++ [normalization x D]))))

def nonnegative (v : Code) : Sparse := ([],[v],false,false)
def signed (r : Sparse × Bool) : ℚ := if r.2 && r.1.2.2.1 then -1 else 1

def entry (r : Sparse × Bool) (j : Code) : ℚ :=
  signed r * ((r.1.1.count j:ℚ) - r.1.2.1.count j)

def rhs (r : Sparse × Bool) : ℚ := signed r * (if r.1.2.2.2 then 1 else 0)

def program (x : Input) (D : List ℕ) : DenseLP.Binary.Instance :=
  let js := columns x.1 x.2.2.1.length
  let rs := (js.map nonnegative ++ rows x D).product [false,true]
  (rs.map (fun r => js.map (entry r)),rs.map rhs,prices x D)

end ThinTrees.Runtime.Deletion
