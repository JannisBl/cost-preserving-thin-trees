module

public import specialized_le_solomon.Balance

@[expose] public section

/-! A scale of the cluster hierarchy, after grouping the old pieces into
connected tiles. The masses are the original sums, before diameter savings. -/
noncomputable section
namespace ThinTrees.LS
open Finset
open scoped Classical

variable {X I J : Type}

/-- A bound for every disjoint batch of contractions at the current scale. -/
def Budget (P : Space X) (L M : ℝ) (s : Finset I) (c : I → Set X) (m : I → ℝ) : Prop :=
  ∀ (K : Type) (t : Finset K) (p : K → Finset I) (d : K → ℝ),
    (∀ k ∈ t, p k ⊆ s) → (∀ k ∈ t, (p k).Nonempty) →
    (t : Set K).PairwiseDisjoint p →
    (∀ k ∈ t, 0 ≤ d k ∧ d k ≤ 4096*L ∧ P.Small (cells (p k) c) (d k)) →
    (∑ k ∈ t, ((∑ i ∈ p k, m i) - d k)) ≤ M

structure Coarse (P : Space X) (J : Type) (L M : ℝ) where
  s : Finset J
  c : J → Set X
  m : J → ℝ
  pos : 0 < L
  nn : 0 ≤ M
  ne : ∀ i ∈ s, (c i).Nonempty
  conn : Linked s c
  mass : ∀ i ∈ s, 0 ≤ m i
  large : 1 < s.card → ∀ i ∈ s, 32*L ≤ m i
  diam : ∀ i ∈ s, P.Small (c i) (128*L)
  small : ∀ i ∈ s, P.Small (c i) (m i)
  pay : Budget P L M s c m

namespace Coarse
variable {P : Space X} {L M : ℝ} (T : Coarse P J L M)

def close (i j : J) : Prop := ∃ x ∈ T.c i, ∃ y ∈ T.c j, P.near x y (2*L)

def gain (t : Finset J) : Prop :=
  t.Nonempty ∧ ∃ d : ℝ, 0 ≤ d ∧ d ≤ 400*L ∧
    P.Small (cells t T.c) d ∧ d + L ≤ ∑ i ∈ t, T.m i

def halo (r : Finset J) : Finset J := T.s.filter fun i =>
  ∃ j ∈ T.s, j ∉ r ∧ ∃ x ∈ T.c i, ∃ y ∈ T.c j, P.near x y (200*L)

def nb (r : Finset J) (i : J) := r.filter (fun j => i = j ∨ touch T.c i j)

theorem close_symm {i j : J} (h : T.close i j) : T.close j i := by
  obtain ⟨x,hx,y,hy,hxy⟩ := h
  exact ⟨_,hy,_,hx,P.symm hxy⟩

theorem close_of_touch {i j : J} (h : touch T.c i j) : T.close i j := by
  obtain ⟨x,hx,hy⟩ := h
  exact ⟨_,hx,_,hy,P.mono (P.refl _) (by linarith [T.pos])⟩

end Coarse
end ThinTrees.LS
