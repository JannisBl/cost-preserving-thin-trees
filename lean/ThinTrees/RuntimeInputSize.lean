module

public import ThinTrees.RuntimeCutLeaves
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds

@[expose] public section

/-! # Bit lengths of the graph and its quotient factors

Vertices and endpoint labels use binary, just as rational coordinates do.
On a feasible graph the edge list pays for enumerating the vertices.
-/

namespace ThinTrees.Runtime.TightSearch
open Turing.MultiTapeTM Marginal

def graphBound (k : ℕ) := 2*k+1 + k*(2*(2*k+1+k)+1)
def budget (k : ℕ) := 2*graphBound k+1 + (k*(2*(3*k+3)+1) + (2*k+1+k))

theorem budget_poly : Time.Poly budget := by
  unfold budget graphBound
  repeat' first | exact Time.Poly.id | exact Time.Poly.const _ | apply Time.Poly.add |
    apply Time.Poly.mul

variable {n m k : ℕ} {G : Graph n m} {x : QVector m}

lemma graph_le (hn : n ≤ k) (hm : m ≤ k) :
    (encGraphData (graph G)).length ≤ graphBound k := by
  have hnat (v : ℕ) (hv : v ≤ k) : (encNat v).length ≤ k := by
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans hv
  rw [graph,encGraphData,length_encProd]
  refine Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hnat n hn)) _) ?_
  refine length_encList_le_mul _ (List.length_ofFn.le.trans hm) ?_
  intro p hp
  obtain ⟨e,rfl⟩ := List.mem_ofFn.mp hp
  rw [length_encProd]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2
    (hnat _ ((G.src e).isLt.le.trans hn))) _) (hnat _ ((G.dst e).isLt.le.trans hn))

theorem point_le (hn : n ≤ k) (hm : m ≤ k) (hb : Marginal.bits x ≤ k) :
    (encPoint (point G x)).length ≤ budget k := by
  rw [point,encPoint,length_encProd]
  refine Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (graph_le hn hm)) _)
    (le_trans ?_ (Nat.le_add_right _ _))
  refine length_encList_le_mul encRat (List.length_ofFn.le.trans hm) ?_
  intro q hq
  obtain ⟨e,rfl⟩ := List.mem_ofFn.mp hq
  have hw := (Finset.le_sup (f := fun i => max (x i).num.natAbs.size (x i).den.size)
    (Finset.mem_univ e)).trans hb
  rw [length_encRat]
  omega

theorem leaf_le (D Z : Label m) (hn : n ≤ k) (hm : m ≤ k) :
    (encLeaf (graph G, maskOf D, maskOf Z)).length ≤ budget k := by
  have he (L : Label m) : (encBits (maskOf L)).length = m := List.length_ofFn
  rw [encLeaf,length_encProd]
  refine Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (graph_le hn hm)) _)
    (le_trans ?_ (Nat.le_add_left _ _))
  simp only [length_encProd,he]
  omega

theorem parameters (hx : real x ∈ G.poly) :
    let k := (encPoint (point G x)).length+1
    n ≤ k ∧ m ≤ k ∧ Marginal.bits x ≤ k := by
  intro k
  have hl : (encList encRat (List.ofFn x)).length + 1 ≤ k := by
    unfold k point encPoint
    rw [length_encProd]
    exact Nat.succ_le_succ (Nat.le_add_left _ _)
  have hm : m ≤ (encList encRat (List.ofFn x)).length :=
    List.length_ofFn.ge.trans (length_le_length_encList encRat _)
  have := order_bound hx
  refine ⟨by omega, by omega, Finset.sup_le fun i _ => ?_⟩
  have h := SizedListEncoding.length_elem_le (encA := encRat) (encL := encList encRat)
    (List.ofFn x) (x i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
  rw [length_encRat] at h
  omega

end ThinTrees.Runtime.TightSearch
