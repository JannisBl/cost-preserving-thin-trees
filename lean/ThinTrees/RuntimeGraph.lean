module

public import ThinTrees.BinaryInput
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat

@[expose] public section

/-! # Binary graph inputs

The edge list is ordered by label, with both endpoints in binary. A
point gives one binary rational for each edge. On feasible inputs the
vertex count is at most the number of edges plus one. Taking the minimum
enforces a polynomial iteration limit on malformed inputs as well.
-/

namespace ThinTrees.Runtime
open Turing.MultiTapeTM ComputableInPolyTime Marginal

abbrev GraphData := ℕ × List (ℕ × ℕ)
abbrev encGraphData := encProd encNat (encList (encProd encNat encNat))
abbrev Point := GraphData × List ℚ
abbrev encPoint := encProd encGraphData (encList encRat)

def vertices (z : Point) := min (z.2.length + 1) z.1.1

theorem vertices_time : ComputableInPolyTime vertices encPoint encUnary :=
  binary_min_unary' (unary_succ.comp (length_list' (snd encGraphData (encList encRat))))
    (fst encGraphData (encList encRat)).fst'

variable {n m : ℕ}

def graph (G : Graph n m) : GraphData :=
  (n, List.ofFn (fun e => ((G.src e).val, (G.dst e).val)))

def point (G : Graph n m) (x : QVector m) : Point :=
  (graph G,List.ofFn x)

theorem order_bound {G : Graph n m} {x : QVector m} (hx : real x ∈ G.poly) :
    n ≤ m+1 := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    obtain ⟨_,T,hT,_⟩ := convexHull_nonempty_iff.mp ⟨_,hx⟩
    apply Nat.succ_le_succ
    simpa [Frame.tree_card G hT] using Finset.card_le_univ T

theorem vertices_point (G : Graph n m) (x : QVector m) (hn : n ≤ m+1) :
    vertices (point G x) = n := by
  simp [vertices,point,graph,hn]

theorem tabulate_eq {α : Type} (k : ℕ) (f : ℕ → α) :
    (List.range k).map f = List.ofFn (fun i : Fin k => f i.val) := by
  apply List.ext_getElem (by simp)
  intros
  simp

@[simp] theorem lookup {α : Type} (f : Fin n → α) (d : α) (i : Fin n) :
    (List.ofFn f).getD i.val d = f i := by
  simp [List.getD_eq_getElem?_getD]

end ThinTrees.Runtime
