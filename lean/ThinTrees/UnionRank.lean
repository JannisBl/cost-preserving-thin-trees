module

public import ThinTrees.Packing
public import ThinTrees.Rank

@[expose] public section
/-! # Packing bases with integral capacities

This proves the rank criterion for the tree packing result used in
Section 2.1. Transfer one copy of an edge to one of the available sets.
Tight constraints that could lose this copy have a largest member by
submodularity. A rank increase there suffices for all smaller tight sets.
-/

noncomputable section
namespace ThinTrees.UnionRank
open Finset
variable {m b r : ℕ} {B : Set (Finset (Fin m))} {c : Fin m → ℕ}
  {U : Fin b → Finset (Fin m)} {e : Fin m} {S D : Finset (Fin m)}

def outside (c : Fin m → ℕ) (S : Finset (Fin m)) := ∑ e, if e ∈ S then 0 else c e

def total (B : Set (Finset (Fin m))) (U : Fin b → Finset (Fin m)) (S : Finset (Fin m)) :=
  ∑ i, baseRank B (U i ∪ S)

def value (B : Set (Finset (Fin m))) (U : Fin b → Finset (Fin m)) (c : Fin m → ℕ)
    (S : Finset (Fin m)) := total B U S + outside c S

def Good (B : Set (Finset (Fin m))) (U : Fin b → Finset (Fin m)) (c : Fin m → ℕ) (r : ℕ) :=
  ∀ S, b*r ≤ value B U c S

theorem mono (hb : B.Nonempty) (h : S ⊆ D) : baseRank B S ≤ baseRank B D := by
  obtain ⟨T,ht,he⟩ := baseRank_attained hb S
  rw [← he]
  exact (card_le_card (inter_subset_inter (Subset.refl _) h)).trans (baseRank_le ht D)

theorem marginal (hb : B.Nonempty) (hx : HasExchange B) (h : S ⊆ D)
    (hd : baseRank B D < baseRank B (insert e D)) : baseRank B S < baseRank B (insert e S) := by
  have hu : insert e S ∪ D = insert e D := by rw [insert_union, union_eq_right.mpr h]
  have hi : S ⊆ insert e S ∩ D := fun i hi => mem_inter.mpr ⟨mem_insert_of_mem hi,h hi⟩
  have ht := baseRank_submod hb hx (insert e S) D
  rw [hu] at ht
  have := mono hb hi
  omega

theorem submod (hb : B.Nonempty) (hx : HasExchange B) (U : Fin b → Finset (Fin m))
    (c : Fin m → ℕ) (S D : Finset (Fin m)) :
    value B U c (S ∪ D) + value B U c (S ∩ D) ≤ value B U c S + value B U c D := by
  have ht : total B U (S ∪ D) + total B U (S ∩ D) ≤ total B U S + total B U D := by
    unfold total
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have hu : U i ∪ (S ∪ D) = (U i ∪ S) ∪ (U i ∪ D) := by ext; simp; tauto
    have hi : U i ∪ (S ∩ D) = (U i ∪ S) ∩ (U i ∪ D) := by ext; simp; tauto
    rw [hu,hi]
    exact baseRank_submod hb hx _ _
  have ho : outside c (S ∪ D) + outside c (S ∩ D) = outside c S + outside c D := by
    unfold outside
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    by_cases hs : e ∈ S <;> by_cases hd : e ∈ D <;> simp [hs,hd]
  unfold value
  omega

theorem outside_insert (he : e ∉ S) : outside c (insert e S) + c e = outside c S := by
  unfold outside
  rw [← add_sum_erase _ _ (mem_univ e), ← add_sum_erase _ (fun i => if i ∈ S then 0 else c i)
    (mem_univ e)]
  have hh : ∀ i ∈ univ.erase e, (if i ∈ insert e S then 0 else c i) =
      (if i ∈ S then 0 else c i) := fun i hi => by simp [(mem_erase.mp hi).1]
  rw [sum_congr rfl hh]
  simp [he,add_comm]

/-- An arbitrary target size permits maximum unions of independent
sets as well as collections of complete bases. -/
def AtLeast (B : Set (Finset (Fin m))) (U : Fin b → Finset (Fin m)) (c : Fin m → ℕ) (z : ℕ) :=
  ∀ S, z ≤ value B U c S

theorem choose_index_for {z : ℕ} (hb : B.Nonempty) (hx : HasExchange B) (hg : AtLeast B U c z)
    (hpos : 0 < b) (he : 0 < c e) :
    ∃ i, ∀ S, e ∉ S → value B U c S = z →
      baseRank B (U i ∪ S) < baseRank B (insert e (U i ∪ S)) := by
  let F := univ.filter fun S : Finset (Fin m) => e ∉ S ∧ value B U c S = z
  by_cases h : F.Nonempty
  · obtain ⟨D,hD,hm⟩ := exists_max_image F card h
    obtain ⟨hd,hdt⟩ := (mem_filter.mp hD).2
    have hi : ∃ i, baseRank B (U i ∪ D) < baseRank B (insert e (U i ∪ D)) := by
      by_contra! hf
      have hle : total B U (insert e D) ≤ total B U D := by
        apply sum_le_sum
        intro i _
        rw [union_insert]
        exact hf i
      have h1 := hg (insert e D)
      have h2 : outside c (insert e D) + c e = outside c D := outside_insert hd
      unfold value at h1 hdt
      omega
    obtain ⟨i,hi⟩ := hi
    refine ⟨i,fun S hs ht => ?_⟩
    have hU : S ∪ D ∈ F := by
      refine mem_filter.mpr ⟨mem_univ _,by simp [hs,hd],?_⟩
      have := submod hb hx U c S D
      have := hg (S ∩ D)
      have := hg (S ∪ D)
      omega
    have hu := eq_of_subset_of_card_le (subset_union_right (s₁ := S) (s₂ := D)) (hm _ hU)
    exact marginal hb hx (union_subset_union (Subset.refl _) (union_eq_right.mp hu.symm)) hi
  · exact ⟨⟨0,hpos⟩,fun S hs ht => (h ⟨S,mem_filter.mpr ⟨mem_univ _,hs,ht⟩⟩).elim⟩

theorem choose_index (hb : B.Nonempty) (hx : HasExchange B) (hg : Good B U c r)
    (hpos : 0 < b) (he : 0 < c e) :
    ∃ i, ∀ S, e ∉ S → value B U c S = b*r →
      baseRank B (U i ∪ S) < baseRank B (insert e (U i ∪ S)) :=
  choose_index_for (z := b*r) hb hx hg hpos he

end ThinTrees.UnionRank
