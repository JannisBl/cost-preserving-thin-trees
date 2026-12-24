module

public import specialized_le_solomon.Coarse
public import specialized_le_solomon.Interface

@[expose] public section

/-! The cluster potential (Le–Solomon, §§6 and 10).

There is no need to select a unique hierarchy. The infimum over covers
gives the same telescoping inequality for every simultaneous contraction.
The possible last cluster at a scale contributes at most 4096 L. -/
noncomputable section
namespace ThinTrees.LS
open Finset
open scoped Classical
variable {X I J K : Type} {P : Space X} {Y : Set X} {L W : ℝ}
  {s : Finset I} {c : I → Set X} {m : I → ℝ} {t : Finset J} {p : J → Finset I}

theorem Split.nonempty (h : Split s t p) (hs : s.Nonempty) : t.Nonempty := by
  obtain ⟨i,hi⟩ := hs
  obtain ⟨j,hj,_⟩ := h.all i hi
  exact ⟨j,hj⟩

theorem Split.inhabited (h : Split s t p) (hn : ∀ i ∈ s, (c i).Nonempty) :
    ∀ j ∈ t, (cells (p j) c).Nonempty := by
  intro j hj
  obtain ⟨i,hi⟩ := h.ne _ hj
  obtain ⟨x,hx⟩ := hn _ (h.sub _ hj hi)
  exact ⟨x,i,hi,hx⟩

theorem cost_nonneg (hL : 0 < L) {w : ℝ} (h : w ∈ costs P Y L) : 0 ≤ w := by
  obtain ⟨I,s,c,m,_,_,_,hm,_,_,rfl⟩ := h
  exact sum_nonneg fun i hi => le_trans (by positivity) (hm i hi).1

theorem cost_bdd (P : Space X) (Y : Set X) (hL : 0 < L) : BddBelow (costs P Y L) :=
  ⟨0,fun _ hw => cost_nonneg hL hw⟩

theorem rebalance (hL : 0 < L)
    (hs : s.Nonempty) (hc : Linked s c) (hn : ∀ i ∈ s, (c i).Nonempty)
    (hm : ∀ i ∈ s, 0 ≤ m i ∧ m i ≤ 4096*L)
    (hd : ∀ i ∈ s, P.Small (c i) (m i)) (hy : Y ⊆ cells s c) :
    ∃ w ∈ costs P Y L, w ≤ (∑ i ∈ s, m i) + 4096*L := by
  let T := 4096*L
  have ht : 0 < T := by unfold T; positivity
  obtain ⟨u,q,hq,hl,hsmall,hlarge⟩ := balanced ht hs hc hn hm hd
  let a (j : Finset I) := ∑ i ∈ q j, m i
  let w (j : Finset I) := max T (min (a j) (4*T))
  have ha (j) (hj : j ∈ u) : 0 ≤ a j :=
    sum_nonneg fun i hi => (hm _ (hq.sub j hj hi)).1
  have hdiam : ∀ j ∈ u, P.Small (cells (q j) c) (w j) := by
    intro j hj x hx y hy'
    have h := (hl j hj).small (m := m)
      (fun _ hi => (hm _ (hq.sub j hj hi)).1) (fun _ hi => hd _ (hq.sub j hj hi))
    by_cases he : a j ≤ 4*T
    · exact P.mono (h x hx y hy') (by unfold w; rw [min_eq_left he]; exact le_max_right _ _)
    exact P.mono (hsmall j hj x hx y hy')
      (by unfold w; rw [min_eq_right (le_of_not_ge he)]; exact le_max_right _ _)
  have hcst : (∑ j ∈ u, w j) ∈ costs P Y L := by
    refine ⟨_,u,_,w,hq.nonempty hs,hq.linked hc hn,hq.inhabited hn,?_,hdiam,?_,rfl⟩
    · exact fun j _ => ⟨le_max_left _ _,max_le (by change T ≤ 4*T; linarith) (min_le_right _ _)⟩
    · rwa [hq.cover]
  refine ⟨_,hcst,?_⟩
  rw [← hq.total m]
  by_cases hbig : 1 < u.card
  · apply le_trans (b := ∑ j ∈ u, a j)
    · exact sum_le_sum fun j hj => max_le (hlarge hbig j hj) (min_le_left _ _)
    exact le_add_of_nonneg_right ht.le
  have hh : (∑ j ∈ u, w j) ≤ ∑ j ∈ u, (a j + T) := by
    refine sum_le_sum fun j hj => max_le (le_add_of_nonneg_left (ha j hj))
      ((min_le_left _ _).trans (le_add_of_nonneg_right ht.le))
  have he : u.card = 1 := by have := card_pos.mpr (hq.nonempty hs); omega
  rw [sum_add_distrib,sum_const,he,one_smul] at hh
  exact hh

theorem exists_cost (h : Initial P Y W) (hL : 0 < L) :
    ∃ w ∈ costs P Y L, w ≤ W + 4096*L := by
  obtain ⟨I,s,c,m,hs,hc,hn,hm,hd,hy,hw⟩ := h (4096*L) (by positivity)
  obtain ⟨w,h',hw'⟩ := rebalance hL hs hc hn hm hd hy
  exact ⟨w,h',hw'.trans (add_le_add_left hw _)⟩

theorem potential_bounds (h : Initial P Y W) (hL : 0 < L) :
    0 ≤ potential P Y L ∧ potential P Y L ≤ W + 4096*L := by
  obtain ⟨w,hw,hle⟩ := exists_cost h hL
  exact ⟨le_csInf ⟨_,hw⟩ (fun _ => cost_nonneg hL),
    (csInf_le (cost_bdd P Y hL) hw).trans hle⟩

/-- Keep every unused node as a singleton. -/
theorem complete_split (sub : ∀ j ∈ t, p j ⊆ s) (ne : ∀ j ∈ t, (p j).Nonempty)
    (dis : (t : Set J).PairwiseDisjoint p) :
    Split s (t.disjSum (s \ t.biUnion p)) (Sum.elim p (fun i => {i})) := by
  constructor
  · rintro (j|i) h
    · exact ne _ (inl_mem_disjSum.mp h)
    exact singleton_nonempty _
  · rintro (j|i) h
    · exact sub _ (inl_mem_disjSum.mp h)
    exact singleton_subset_iff.mpr (mem_sdiff.mp (inr_mem_disjSum.mp h)).1
  · apply dis_of_unique
    rintro (a|a) ha (b|b) hb i hi hj
    · exact congrArg Sum.inl (unique_of_dis dis (inl_mem_disjSum.mp ha) (inl_mem_disjSum.mp hb) hi hj)
    · have h := (mem_sdiff.mp (inr_mem_disjSum.mp hb)).2
      obtain rfl := mem_singleton.mp hj
      exact (h (mem_biUnion.mpr ⟨a,inl_mem_disjSum.mp ha,hi⟩)).elim
    · have h := (mem_sdiff.mp (inr_mem_disjSum.mp ha)).2
      obtain rfl := mem_singleton.mp hi
      exact (h (mem_biUnion.mpr ⟨b,inl_mem_disjSum.mp hb,hj⟩)).elim
    exact congrArg Sum.inr ((mem_singleton.mp hi).symm.trans (mem_singleton.mp hj))
  · intro i hi
    by_cases h : i ∈ t.biUnion p
    · obtain ⟨j,hj,hij⟩ := mem_biUnion.mp h
      exact ⟨.inl j,inl_mem_disjSum.mpr hj,hij⟩
    exact ⟨.inr i,inr_mem_disjSum.mpr (mem_sdiff.mpr ⟨hi,h⟩),mem_singleton_self _⟩

theorem potential_budget (hL : 0 < L)
    (hs : s.Nonempty) (hc : Linked s c) (hn : ∀ i ∈ s, (c i).Nonempty)
    (hm : ∀ i ∈ s, 0 ≤ m i ∧ m i ≤ 4096*L)
    (hd : ∀ i ∈ s, P.Small (c i) (m i)) (hy : Y ⊆ cells s c) :
    Budget P L ((∑ i ∈ s, m i) - potential P Y L + 4096*L) s c m := by
  intro J t p d sub ne dis hd'
  have split := complete_split sub ne dis
  let m' := Sum.elim d m
  let c' := fun j => cells (Sum.elim p (fun i => {i}) j) c
  have cost : ∀ j ∈ t.disjSum (s \ t.biUnion p),
      (0 ≤ m' j ∧ m' j ≤ 4096*L) ∧ P.Small (c' j) (m' j) := by
    rintro (j|i) h
    · obtain ⟨h1,h2,h3⟩ := hd' j (inl_mem_disjSum.mp h)
      exact ⟨⟨h1,h2⟩,h3⟩
    have hi := (mem_sdiff.mp (inr_mem_disjSum.mp h)).1
    have he : c' (.inr i) = c i := by ext; simp [c',cells]
    rw [he]
    exact ⟨hm _ hi,hd _ hi⟩
  obtain ⟨w,hw,hbound⟩ := rebalance hL (split.nonempty hs) (split.linked hc hn)
    (split.inhabited hn) (fun j hj => (cost j hj).1) (fun j hj => (cost j hj).2)
    (show Y ⊆ cells _ c' by unfold c'; rwa [split.cover])
  have le := (csInf_le (cost_bdd P Y hL) hw).trans hbound
  have hsub : t.biUnion p ⊆ s := by
    intro i hi
    obtain ⟨j,hj,hij⟩ := mem_biUnion.mp hi
    exact sub _ hj hij
  rw [sum_disjSum] at le
  change potential P Y L ≤ (∑ j ∈ t, d j) + (∑ i ∈ s \ t.biUnion p, m i) + 4096*L at le
  rw [sum_sub_distrib,← sum_biUnion dis]
  linarith [sum_sdiff (f := m) hsub]

end ThinTrees.LS
