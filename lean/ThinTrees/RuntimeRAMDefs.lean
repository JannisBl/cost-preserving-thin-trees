module

public import ThinTrees.OAIDense
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat

@[expose] public section

/-! # Finite tapes for the rational RAM

The actual LP algorithm has two unbounded register banks. Here both are
represented by lists of a fixed length, selected before execution. All
direct reads use literal register numbers. The bound on indirect reads
will come from the address bound for the actual trace. The tag is not
needed to read the scalar output, but the halt bit freezes both tapes.
-/

namespace ThinTrees.DenseLP.Machine.BitRAM
open OAI.Optimization.LinearProgramming.RAM
open Turing.MultiTapeTM

abbrev Snapshot := ℕ × Bool × List ℚ × List ℕ

def enc : Snapshot ↪ List Bool :=
  encProd encUnary (encProd encBool (encProd (encList encRat) (encList encUnary)))

def direct : Instr → ℕ
  | .const d _ | .addrConst d _ => d
  | .copy d a | .load d a | .store d a | .addrCopy d a
  | .incr d a | .decr d a | .addrLoad d a | .addrStore d a
  | .branchLT d a _ _ | .branchAddrLT d a _ _ => d + a
  | .add d a b | .sub d a b | .mul d a b | .div d a b => d + a + b
  | .jump _ | .halt _ => 0

def cells (P : Machine) (s : ℕ) :=
  2 * (s + 1) + 1 + P.addresses s + (P.code.map direct).sum

theorem cells_poly (P : Machine) : Time.Poly (cells P) :=
  .add (.add (.add (.mul (.const 2) (.add .id (.const 1))) (.const 1)) P.addresses_poly) (.const _)

theorem cells_lb (P : Machine) (s : ℕ) : 2*(s+1)+1 ≤ cells P s := by
  unfold cells
  omega

theorem lt_cells (P : Machine) (s : ℕ) : s < cells P s := by
  have := cells_lb P s
  omega

def clip (n : ℕ) (u : State ℚ) : Snapshot :=
  (u.pc, u.output.isSome, (List.range n).map u.data, (List.range n).map u.index)

def initial (n m d : ℕ) (xs : List ℚ) : Snapshot := clip n (start [m,d] xs)

def read {α : Type} [Zero α] (l : List α) (i : ℕ) : α := l[i]?.getD 0

def write {α : Type} [Zero α] (l : List α) (d : ℕ) (x : α) :=
  (List.range l.length).map (fun i => if i = d then x else read l i)

def putQ (v : Snapshot) (d : ℕ) (x : ℚ) : Snapshot :=
  (v.1 + 1, v.2.1, write v.2.2.1 d x, v.2.2.2)

def putN (v : Snapshot) (d : ℕ) (x : ℕ) : Snapshot :=
  (v.1 + 1, v.2.1, v.2.2.1, write v.2.2.2 d x)

def exec (i : Instr) (v : Snapshot) : Snapshot :=
  let q := read v.2.2.1
  let n := read v.2.2.2
  match i with
  | .const d x => putQ v d x
  | .copy d a => putQ v d (q a)
  | .add d a b => putQ v d (q a + q b)
  | .sub d a b => putQ v d (q a - q b)
  | .mul d a b => putQ v d (q a * q b)
  | .div d a b => if q b = 0 then v else putQ v d (q a / q b)
  | .load d a => putQ v d (q (n a))
  | .store a d => putQ v (n a) (q d)
  | .addrConst d x => putN v d x
  | .addrCopy d a => putN v d (n a)
  | .incr d a => putN v d (n a + 1)
  | .decr d a => putN v d (n a - 1)
  | .addrLoad d a => putN v d (n (n a))
  | .addrStore a d => putN v (n a) (n d)
  | .branchLT a b y z => (if q a < q b then y else z, v.2)
  | .branchAddrLT a b y z => (if n a < n b then y else z, v.2)
  | .jump t => (t, v.2)
  | .halt _ => (v.1, true, v.2.2)

def dispatch (code : Program) (k : ℕ) (v : Snapshot) :=
  (code[k]?.map (fun i => exec i v)).getD v

def tick (code : Program) (v : Snapshot) : Snapshot :=
  if v.2.1 then v else dispatch code v.1 v

def run (P : Machine) (s m d : ℕ) (xs : List ℚ) : Snapshot :=
  (tick P.code)^[P.instructions s] (initial (cells P s) m d xs)

end ThinTrees.DenseLP.Machine.BitRAM
