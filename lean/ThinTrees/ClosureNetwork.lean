module

public import ThinTrees.ProductFace

@[expose] public section

/-! # Maximum closure by a directed minimum cut, Sections 2.1 and 2.3

There is one node per vertex and one per edge. In the sum of capacities
we include the two forcing arcs at each vertex, giving unused ones zero
capacity. A cut fixes the source and sink on opposite shores and records
the vertices and edges on the source shore.
-/

noncomputable section
namespace ThinTrees.Closure
open Finset

variable {n m : ℕ}

structure Network (n m : ℕ) where
  G : Graph n m
  x : EdgeVec m
  fee : ℝ
  forceIn : Finset (Fin n)
  forceOut : Finset (Fin n)

abbrev Node (n m : ℕ) := (Fin n ⊕ Fin m) ⊕ Bool
abbrev Arc (n m : ℕ) := (Fin m ⊕ Fin n) ⊕ ((Fin m ⊕ Fin m) ⊕ (Fin n ⊕ Fin n))
abbrev Cut (n m : ℕ) := Finset (Fin n) × Finset (Fin m)

def source : Node n m := .inr true
def sink : Node n m := .inr false
def vertex (v : Fin n) : Node n m := .inl (.inl v)
def edge (e : Fin m) : Node n m := .inl (.inr e)

def on (C : Cut n m) : Node n m → Bool
  | .inl (.inl v) => decide (v ∈ C.1)
  | .inl (.inr e) => decide (e ∈ C.2)
  | .inr b => b

theorem network_size (n m : ℕ) : Fintype.card (Node n m) = n + m + 2 ∧
    Fintype.card (Arc n m) = 3*n + 3*m := by
  simp [Node,Arc]
  omega

/-- These pairs encode every choice of the source shore. -/
theorem represents (s : Node n m → Bool) (hs : s source = true) (ht : s sink = false) :
    ∃ C : Cut n m, on C = s := by
  refine ⟨(univ.filter fun v ↦ s (vertex v),univ.filter fun e ↦ s (edge e)),?_⟩
  funext i
  rcases i with (v|e)|(_|_)
  · exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (mem_filter_univ _))
  · exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (mem_filter_univ _))
  · exact ht.symm
  exact hs.symm

namespace Network
variable (N : Network n m)

def big := ∑ e, N.x e + N.fee * n + 1

/-- Tail, head and capacity. Parallel arcs retain separate labels. -/
def arc : Arc n m → Node n m × Node n m × ℝ
  | .inl (.inl e) => (source,edge e,N.x e)
  | .inl (.inr v) => (vertex v,sink,N.fee)
  | .inr (.inl (.inl e)) => (edge e,vertex (N.G.src e),N.big)
  | .inr (.inl (.inr e)) => (edge e,vertex (N.G.dst e),N.big)
  | .inr (.inr (.inl v)) => (source,vertex v,if v ∈ N.forceIn then N.big else 0)
  | .inr (.inr (.inr v)) => (vertex v,sink,if v ∈ N.forceOut then N.big else 0)

def cost (C : Cut n m) :=
  ∑ i, if on C (N.arc i).1 = true ∧ on C (N.arc i).2.1 = false then (N.arc i).2.2 else 0

def violations (C : Cut n m) :=
  (univ.filter fun e ↦ e ∈ C.2 ∧ N.G.src e ∉ C.1).card +
  (univ.filter fun e ↦ e ∈ C.2 ∧ N.G.dst e ∉ C.1).card +
  (univ.filter fun v ↦ v ∉ C.1 ∧ v ∈ N.forceIn).card +
  (univ.filter fun v ↦ v ∈ C.1 ∧ v ∈ N.forceOut).card

def allowed (W : Finset (Fin n)) : Prop := N.forceIn ⊆ W ∧ Disjoint W N.forceOut

def closed (C : Cut n m) : Prop := N.allowed C.1 ∧ C.2 ⊆ N.G.inside C.1

def objective (W : Finset (Fin n)) := (∑ e ∈ N.G.inside W, N.x e) - N.fee * W.card

def lift (W : Finset (Fin n)) : Cut n m := (W,N.G.inside W)

def Minimum (C : Cut n m) : Prop := ∀ D, N.cost C ≤ N.cost D

lemma minimum_exists : ∃ C, N.Minimum C := by
  obtain ⟨C,_,h⟩ := exists_min_image univ N.cost univ_nonempty
  exact ⟨C,fun D ↦ h D (mem_univ _)⟩

lemma violations_zero (C : Cut n m) : N.violations C = 0 ↔ N.closed C := by
  simp only [violations,Nat.add_eq_zero_iff,card_eq_zero,filter_eq_empty_iff,mem_univ,
    forall_const,closed,allowed,disjoint_left,Finset.subset_iff,Graph.mem_inside]
  grind

private lemma ite_sum {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] (b : ℝ) :
    (∑ i, if p i then b else 0) = b * (univ.filter p).card := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]

lemma cost_eq (C : Cut n m) :
    N.cost C = (∑ e, N.x e) - (∑ e ∈ C.2, N.x e) +
      N.fee * C.1.card + N.big * N.violations C := by
  have h1 : (∑ e, if e ∉ C.2 then N.x e else 0) =
      (∑ e, N.x e) - ∑ e ∈ C.2, N.x e := by
    rw [← sum_filter,show (univ.filter fun e ↦ e ∉ C.2) = C.2ᶜ by ext; simp]
    linarith [sum_add_sum_compl C.2 N.x]
  simp only [cost,Fintype.sum_sum_type,arc,source,edge,vertex,sink,on,decide_eq_true_eq,
    decide_eq_false_iff_not,true_and,and_true,← ite_and]
  rw [h1,ite_sum,ite_sum,ite_sum,ite_sum,ite_sum]
  simp only [filter_mem_eq_inter,univ_inter,violations,Nat.cast_add]
  ring

lemma lift_cost {W} (hw : N.allowed W) :
    N.cost (N.lift W) = (∑ e, N.x e) - N.objective W := by
  have h := (N.violations_zero (N.lift W)).mpr ⟨hw,Subset.refl _⟩
  rw [cost_eq,h]
  simp only [lift,objective,Nat.cast_zero]
  ring

lemma optimum {C : Cut n m} (hx : ∀ e, 0 ≤ N.x e) (hf : 0 ≤ N.fee)
    (hd : Disjoint N.forceIn N.forceOut) (h : N.Minimum C) :
    N.allowed C.1 ∧ ∀ W, N.allowed W → N.objective W ≤ N.objective C.1 := by
  have hnonneg (S) : 0 ≤ ∑ e ∈ S, N.x e := sum_nonneg fun e _ ↦ hx e
  have hbig : 0 < N.big := by have := hnonneg univ; unfold big; positivity
  have hgood : N.closed C := by
    by_contra hn
    have hv : (1:ℝ) ≤ N.violations C := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt (N.violations_zero C).mp hn)
    have hlo : N.big ≤ N.cost C := by
      rw [cost_eq]
      have hs := sum_le_sum_of_subset_of_nonneg (s := C.2) (t := univ) (f := N.x)
        (subset_univ _) (fun e _ _ ↦ hx e)
      linarith [mul_le_mul_of_nonneg_left hv hbig.le,mul_nonneg hf (Nat.cast_nonneg (α:=ℝ) C.1.card)]
    have hhi := h (N.lift N.forceIn)
    rw [N.lift_cost ⟨Subset.refl _,hd⟩] at hhi
    have hcard : (N.forceIn.card:ℝ) ≤ n := by exact_mod_cast
      (show N.forceIn.card ≤ n from by simpa using card_le_univ N.forceIn)
    unfold objective at hhi
    unfold big at hlo
    linarith [hnonneg (N.G.inside N.forceIn),mul_le_mul_of_nonneg_left hcard hf]
  refine ⟨hgood.1,fun W hw ↦ ?_⟩
  have hh := h (N.lift W)
  rw [N.lift_cost hw,cost_eq,(N.violations_zero C).mpr hgood,Nat.cast_zero] at hh
  have hs := sum_le_sum_of_subset_of_nonneg (f := N.x) hgood.2 (fun e _ _ ↦ hx e)
  unfold objective at *
  linarith

end Network
end ThinTrees.Closure
