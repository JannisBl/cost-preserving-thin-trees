module

public import specialized_le_solomon.Parts

@[expose] public section

/-!
# Ends of the residual paths

In the part of the cluster graph left after processing branch vertices,
every vertex has degree at most two. Each component with an edge to the
outside contains a boundary vertex. Count the possible path ends by
growing the set of boundary vertices, with one extra seed.
-/
namespace ThinTrees.LS
open Finset
open scoped Classical

variable {I X : Type} {s : Finset I} {c : I → Set X}

private noncomputable def degreeIn (c : I → Set X) (t : Finset I) (i : I) : ℕ :=
  (t.filter fun j => i ≠ j ∧ touch c i j).card

private theorem degree_sum_insert {t : Finset I} {i j : I}
    (hi : i ∉ t) (hj : j ∈ t) (ht : touch c i j) :
    (∑ k ∈ t, degreeIn c t k) + 2 ≤ ∑ k ∈ insert i t, degreeIn c (insert i t) k := by
  have hne : i ≠ j := by rintro rfl; contradiction
  have hone : 1 ≤ degreeIn c (insert i t) i :=
    card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_insert_of_mem hj, hne, ht⟩⟩
  have htwo : (∑ k ∈ t, degreeIn c t k) + 1 ≤ ∑ k ∈ t, degreeIn c (insert i t) k := by
    have h : (∑ k ∈ t, (degreeIn c t k + if k = j then 1 else 0)) ≤
        ∑ k ∈ t, degreeIn c (insert i t) k := by
      apply sum_le_sum
      intro k _
      by_cases hk : k = j
      · subst k
        have hn : i ∉ t.filter (fun a => j ≠ a ∧ touch c j a) :=
          fun h => hi (mem_filter.mp h).1
        unfold degreeIn
        rw [ite_eq_left rfl, filter_insert, ite_eq_left (And.intro hne.symm ht.swap),
          card_insert_of_notMem hn]
      · rw [ite_eq_right hk, add_zero]
        exact card_le_card (filter_subset_filter _ (subset_insert _ _))
    simpa [sum_add_distrib, hj] using h
  rw [sum_insert hi]
  omega

/-- The number of degree-zero and degree-one cells in the residual set
is at most twice the number of boundary cells plus two. -/
theorem leaves_le (hc : Linked s c) (r b : Finset I) (hr : r ⊆ s) (hb : b ⊆ r)
    (boundary : ∀ i ∈ r, ∀ j ∈ s, j ∉ r → touch c i j → i ∈ b)
    (deg : ∀ i ∈ r, (r.filter (fun j => i ≠ j ∧ touch c i j)).card ≤ 2) :
    (r.filter (fun i => (r.filter (fun j => i ≠ j ∧ touch c i j)).card ≤ 1)).card ≤
      2*b.card+2 := by
  rcases r.eq_empty_or_nonempty with rfl | ⟨a,ha⟩
  · simp
  let ok (t : Finset I) := a ∈ t ∧ b ⊆ t ∧
    2 * t.card ≤ (∑ i ∈ t, degreeIn c t i) + 2*b.card+2
  have hinit : ok (insert a b) := by
    refine ⟨mem_insert_self ..,subset_insert ..,?_⟩
    have := card_insert_le a b
    omega
  obtain ⟨t, ht, hmax⟩ := (r.powerset.filter ok).exists_max_image Finset.card
    ⟨insert a b, mem_filter.mpr ⟨mem_powerset.mpr (insert_subset ha hb), hinit⟩⟩
  obtain ⟨ht, hat, hbt, hsum⟩ := mem_filter.mp ht
  have htr := mem_powerset.mp ht
  have hfull : t = r := by
    by_contra hn
    have hne : (r \ t).Nonempty :=
      sdiff_nonempty.mpr (fun h => hn (Subset.antisymm htr h))
    have hsmall : r \ t ≠ s := by
      intro he
      exact (mem_sdiff.mp (show a ∈ r \ t by rw [he]; exact hr ha)).2 hat
    obtain ⟨i,hi,j,hj,hout,hij⟩ := hc _ (sdiff_subset.trans hr) hne hsmall
    obtain ⟨hir,hit⟩ := mem_sdiff.mp hi
    have hjr : j ∈ r := by
      by_contra h
      exact hit (hbt (boundary i hir j hj h hij))
    have hjt : j ∈ t := by
      by_contra h
      exact hout (mem_sdiff.mpr ⟨hjr,h⟩)
    have hnew : ok (insert i t) := by
      refine ⟨mem_insert_of_mem hat,hbt.trans (subset_insert _ _),?_⟩
      have := degree_sum_insert hit hjt hij
      rw [card_insert_of_notMem hit]
      omega
    have h := hmax _ (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hir htr), hnew⟩)
    rw [card_insert_of_notMem hit] at h
    omega
  subst t
  have hu : (∑ i ∈ r, degreeIn c r i) + (r.filter (fun i => degreeIn c r i ≤ 1)).card ≤
      2*r.card := by
    have h : (∑ i ∈ r, (degreeIn c r i + if degreeIn c r i ≤ 1 then 1 else 0)) ≤
        ∑ _i ∈ r, 2 := by
      apply sum_le_sum
      intro i hi
      have hdi : degreeIn c r i ≤ 2 := deg i hi
      split <;> omega
    simpa [sum_add_distrib, sum_boole, Nat.mul_comm] using h
  change (r.filter (fun i => degreeIn c r i ≤ 1)).card ≤ _
  omega

end ThinTrees.LS
