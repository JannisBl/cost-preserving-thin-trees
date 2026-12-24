module

public import ThinTrees.PrizeScales

@[expose] public section

/-! # Binary input length in Section 1

The graph is an edge list with binary vertex and edge counts. A rational
uses a sign, the binary magnitude of its reduced numerator and its positive
denominator. Natural numbers use a continuation bit per digit and a final
stop bit. The cancellation lemmas permit arbitrary following fields.
-/

namespace ThinTrees.BinaryInput
open Marginal
variable {n m : ℕ}

def word : List Bool → List Bool
  | [] => [false]
  | a :: xs => true :: a :: word xs

lemma word_length (l : List Bool) : (word l).length = 2*l.length + 1 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [word,ih]; omega

lemma word_cancel {x y u v : List Bool} (h : word x ++ u = word y ++ v) :
    x = y ∧ u = v := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [word]
  | cons a xs ih =>
    cases y with
    | nil => simp [word] at h
    | cons b ys =>
      simp only [word,List.cons_append,List.cons.injEq] at h
      obtain ⟨_,rfl,h⟩ := h
      obtain ⟨rfl,rfl⟩ := ih h
      exact ⟨rfl,rfl⟩

def nat (a : ℕ) := word a.bits

@[simp] lemma nat_length (a : ℕ) : (nat a).length = 2*a.size + 1 := by
  rw [nat,word_length,Nat.size_eq_bits_len]

def Delimited {α : Type} (f : α → List Bool) : Prop :=
  ∀ ⦃a b : α⦄ ⦃u v : List Bool⦄, f a ++ u = f b ++ v → a = b ∧ u = v

theorem nat_delimited : Delimited nat := by
  intro a b u v h
  obtain ⟨ha,hv⟩ := word_cancel h
  exact ⟨Nat.eq_of_testBit_eq fun i => by rw [Nat.testBit_eq_inth,Nat.testBit_eq_inth,ha],hv⟩

def rat (a : ℚ) := decide (a.num < 0) :: (nat a.num.natAbs ++ nat a.den)

@[simp] lemma rat_length (a : ℚ) :
    (rat a).length = 2*a.num.natAbs.size + 1 + (2*a.den.size + 1) + 1 := by
  simp [rat]

theorem rat_delimited : Delimited rat := by
  intro a b u v h
  simp only [rat,List.cons_append,List.cons.injEq,List.append_assoc] at h
  obtain ⟨hs,h⟩ := h
  obtain ⟨hn,h⟩ := nat_delimited h
  obtain ⟨hd,h⟩ := nat_delimited h
  have hsign : a.num < 0 ↔ b.num < 0 := by simpa using hs
  exact ⟨Rat.ext (by omega) hd,h⟩

def fields {α : Type} (f : α → List Bool) : {k : ℕ} → (Fin k → α) → List Bool
  | 0, _ => []
  | _+1, g => f (g 0) ++ fields f (Fin.tail g)

theorem fields_delimited {α : Type} {f : α → List Bool} (hf : Delimited f) :
    Delimited (fields (k := m) f) := by
  induction m with
  | zero =>
    intro g g' u v h
    exact ⟨funext fun i => Fin.elim0 i,h⟩
  | succ m ih =>
    intro g g' u v h
    simp only [fields,List.append_assoc] at h
    obtain ⟨hz,h⟩ := hf h
    obtain ⟨hs,h⟩ := ih h
    exact ⟨funext (Fin.cases hz fun i => congrFun hs i),h⟩

lemma fields_count {α : Type} {f : α → List Bool} (hf : ∀ a, 1 ≤ (f a).length)
    (g : Fin m → α) : m ≤ (fields f g).length := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    rw [fields,List.length_append,add_comm (f (g 0)).length]
    exact Nat.add_le_add (ih _) (hf _)

lemma field_le {α : Type} (f : α → List Bool) (g : Fin m → α) (i : Fin m) :
    (f (g i)).length ≤ (fields f g).length := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [fields,List.length_append]
    refine Fin.cases (Nat.le_add_right _ _) (fun j => ?_) i
    exact (ih (Fin.tail g) j).trans (Nat.le_add_left _ _)

def vertex (i : Fin n) := nat i.val

theorem vertex_delimited : Delimited (vertex (n := n)) := by
  intro i j u v h
  obtain ⟨he,h⟩ := nat_delimited h
  exact ⟨Fin.ext he,h⟩

def base (G : Graph n m) (x : QVector m) :=
  nat n ++ nat m ++ fields vertex G.src ++ fields vertex G.dst ++ fields rat x

def signed (G : Graph n m) (x c : QVector m) := base G x ++ fields rat c

def prize (G : Graph n m) (x d p : QVector m) (η : ℚ) :=
  base G x ++ fields rat d ++ fields rat p ++ rat η

lemma dimensions {G : Graph n m} {x : QVector m} {n' m' : ℕ}
    {H : Graph n' m'} {y : QVector m'} {u v : List Bool}
    (h : base G x ++ u = base H y ++ v) : n = n' ∧ m = m' := by
  simp only [base,List.append_assoc] at h
  exact ⟨(nat_delimited h).1,(nat_delimited (nat_delimited h).2).1⟩

theorem base_cancel {G H : Graph n m} {x y : QVector m} {u v : List Bool}
    (h : base G x ++ u = base H y ++ v) : G = H ∧ x = y ∧ u = v := by
  simp only [base,List.append_assoc] at h
  obtain ⟨hs,h⟩ := fields_delimited vertex_delimited (nat_delimited (nat_delimited h).2).2
  obtain ⟨hd,h⟩ := fields_delimited vertex_delimited h
  exact ⟨by cases G; cases H; simp_all only,
    fields_delimited rat_delimited h⟩

lemma vector_bound (x : QVector m) : Marginal.bits x ≤ (fields rat x).length := by
  refine Finset.sup_le fun i _ => ?_
  have h := field_le rat x i
  rw [rat_length] at h
  exact max_le (by omega) (by omega)

/-- Connectivity pays for the vertex count, even with a binary header.
The proof also covers the one-vertex graph with no edges. -/
theorem base_bound {G : Graph (n+1) m} {x : QVector m} (hx : real x ∈ G.poly) :
    n+1+m+Marginal.bits x+1 ≤ (base G x).length := by
  obtain ⟨_,T,hT,_⟩ := convexHull_nonempty_iff.mp ⟨_,hx⟩
  have hn : n ≤ m := by simpa [Frame.tree_card G hT] using Finset.card_le_univ T
  have hv (i : Fin (n+1)) : 1 ≤ (vertex i).length := by simp [vertex]
  have hs := fields_count hv G.src
  have hd := fields_count hv G.dst
  have hw := vector_bound x
  simp only [base,List.length_append,nat_length]
  omega

theorem signed_bound {G : Graph (n+1) m} {x : QVector m} (hx : real x ∈ G.poly)
    (c : QVector m) :
    n+1+m+Marginal.bits x+Marginal.bits c ≤ (signed G x c).length := by
  rw [signed,List.length_append]
  exact Nat.add_le_add (Nat.le_of_succ_le (base_bound hx)) (vector_bound c)

theorem prize_bound {G : Graph (n+1) m} {x : QVector m} (hx : real x ∈ G.poly)
    (d p : QVector m) (η : ℚ) :
    PrizeAlgorithm.inputSize (n+1) x d p η ≤ (prize G x d p η).length + ⌈η⁻¹⌉₊ := by
  have := base_bound hx
  have := vector_bound d
  have := vector_bound p
  simp only [PrizeAlgorithm.inputSize,prize,List.length_append,rat_length]
  omega

end ThinTrees.BinaryInput
