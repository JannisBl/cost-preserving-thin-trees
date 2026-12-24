module

public import ThinTrees.ExecTerminalTyped

@[expose] public section

/-! # Constructing the terminal chart from the rational program

Each affine entry is read at zero and at every coordinate unit.
The matrix entry uses the four sums in the grounded SDP: pairs,
path, selected pairs less deletions, and oriented triangles. -/

namespace ThinTrees.ExecTerminal
open RuntimeTerminal
open Runtime.PrizeWalk (Token encToken)
open Turing.MultiTapeTM

abbrev Sample := Bool × Slot
abbrev encSample := encProd encBool encSlot
abbrev Pair := Token × Token
abbrev encPair := encProd encToken encToken
abbrev Task := Data × List Bool
abbrev encTask := encProd Runtime.Halving.encForm encBits

def zero : Sample := (false,default)
def basis (i : Slot) : Sample := (true,i)
def read (x : Sample) (i : Slot) : ℚ := if x.1 && decide (x.2 = i) then 1 else 0

def support (s : List Bool) (a : Slot) : Bool :=
  if a.1 then decide (Midpoint.SDP.Distinct a.2.2)
  else s.getD a.2.1 false

def fromSlot (s : List Bool) (x : Sample) (a : Slot) : ℚ :=
  if support s a then read x a else 0

def one (s : List Bool) (i : ℕ) : ℚ := if s.getD i false then 1 else 0

def atRow (s : List Bool) (r : Row) (x : Sample) : ℚ :=
  let a := r.2
  let v := fromSlot s x a
  if r.1 && !a.1 then one s a.2.1 - v else v

def endPoint (f : Data) : Token :=
  ((vertices f.1.1).filter fun v => !(f.2.1.map Prod.fst).contains v).headD default

def unit (g a i : Token) : ℚ := if a = g then 0 else if i = a then 1 else 0
def col (g : Token) (t : Pair) (i : Token) := unit g t.1 i - unit g t.2 i
def atPair (g : Token) (p t : Pair) := col g t p.1 * col g t p.2
def chord (i : ℕ) : Pair := ((i,false),(i,true))
def atTri (g : Token) (p : Pair) (t : Tri) :=
  atPair g p (t.1,t.2.1) + atPair g p (t.2.1,t.2.2) - atPair g p (t.1,t.2.2)

def atMatrix (q : Task) (p : Pair) (x : Sample) :=
  let f := q.1
  let l := ids f.1.1
  let g := endPoint f
  (1/2 + f.2.2.2.2.1) * (l.map (fun i => atPair g p (chord i))).sum +
    f.2.2.2.2.2 * (f.2.1.map (atPair g p)).sum -
    (l.map fun i => (one q.2 i - fromSlot q.2 x (del i)) * atPair g p (chord i)).sum -
    ((triangles f.1.1).map fun t => fromSlot q.2 x (mulT t) * atTri g p t).sum

def entry (l : List Slot) (f : Sample → ℚ) : Entry :=
  (f zero,l.map fun i => f zero - f (basis i))

def assemble (q : Task) : ProgramData :=
  let s := q.1.1.1
  let vs := vertices s
  let js := slots s
  ((rowIds s).map fun r => entry js (atRow q.2 r),
    vs.map fun i => vs.map fun j => entry js (atMatrix q (i,j)),List.range vs.length)

def price (q : Task) (a : Slot) : ℚ :=
  if !a.1 && q.2.getD a.2.1 false then q.1.1.2.getD ((ids q.1.1.1).idxOf a.2.1) 0 else 0

def initial (q : Task) (a : Slot) : ℚ :=
  if support q.2 a then
    if a.1 then 1 / (100 * ((vertices q.1.1.1).length:ℚ)^6) else 3/4
  else 0

def instanceOf (q : Task) : Input :=
  let js := slots q.1.1.1
  let ε := q.1.2.2.2.2.1
  (assemble q,js.map (price q),js.map (initial q),js.map (support q.2),q.1.2.2.2.2.2,ε^2/4)

def addresses (s : List Bool) := (List.range s.length).map fun i => (slots s).idxOf (del i)

def retain (M : DenseLP.Machine) (f : Data) (s : List Bool) :=
  RuntimeRetained.finish (addresses f.1.1) (compute M (instanceOf (f,s))) s f.2.2.2.2.1

end ThinTrees.ExecTerminal
