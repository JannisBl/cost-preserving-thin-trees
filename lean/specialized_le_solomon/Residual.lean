module

public import specialized_le_solomon.Coarse
public import specialized_le_solomon.Degree

@[expose] public section

/-! # The residual part of a scale

A center with three close neighbors saves at least a scale unit, since
each route uses at most three of the four old tiles. Removing all such
opportunities leaves degree at most two. A selected edge between tiles
not touching in the connected cover must therefore join two path ends,
unless one endpoint is in the removed part.
-/

noncomputable section
namespace ThinTrees.LS.Coarse
open Finset
open scoped Classical

variable {X J : Type} {P : Space X} {L M : ℝ} (T : Coarse P J L M)
  {r : Finset J} {i j k : J}

private theorem tile_le (hr : r ⊆ T.s) (hg : ∀ t ⊆ r, ¬T.gain t) (hi : i ∈ r) :
    T.m i ≤ 129*L := by
  by_contra! h
  apply hg {i} (singleton_subset_iff.mpr hi)
  refine ⟨singleton_nonempty _,128*L,by linarith [T.pos],by linarith [T.pos],?_,?_⟩
  · rintro x ⟨a,ha,hx⟩ y ⟨b,hb,hy⟩
    rw [mem_singleton] at ha hb
    subst a b
    exact T.diam _ (hr hi) _ hx _ hy
  · rw [sum_singleton]; linarith

private theorem two_tiles (hi : i ∈ T.s) (hj : j ∈ T.s)
    (hij : T.close i j) {x y : X} (hx : x ∈ T.c i) (hy : y ∈ T.c j) :
    P.near x y (T.m i + 2*L + T.m j) := by
  obtain ⟨u,hu,v,hv,h⟩ := hij
  exact P.tri (P.tri (T.small _ hi _ hx _ hu) h) (T.small _ hj _ hv _ hy)

private theorem three_tiles (hi : i ∈ T.s) (hj : j ∈ T.s) (hk : k ∈ T.s)
    (hij : T.close i j) (hik : T.close i k)
    {x y : X} (hx : x ∈ T.c j) (hy : y ∈ T.c k) :
    P.near x y ((∑ a ∈ ({i,j,k} : Finset J), T.m a) + 4*L) := by
  by_cases hjk : j = k
  · subst k
    have h : T.m j ≤ ∑ a ∈ ({i,j,j} : Finset J), T.m a := by
      apply single_le_sum _ (by simp)
      intro a ha
      simp at ha
      rcases ha with rfl|rfl
      · exact T.mass _ hi
      · exact T.mass _ hj
    exact P.mono (T.small _ hj _ hx _ hy) (by linarith [T.pos])
  by_cases hij' : i = j
  · subst i
    refine P.mono (T.two_tiles hj hk hik hx hy) ?_
    simp [hjk]
    linarith [T.pos]
  by_cases hik' : i = k
  · subst i
    refine P.mono (T.two_tiles hj hk (T.close_symm hij) hx hy) ?_
    rw [show ({k,j,k} : Finset J) = {j,k} by ext; simp]
    simp [hjk]
    linarith [T.pos]
  obtain ⟨u,hu,v,hv,h⟩ := hij
  obtain ⟨w,hw,z,hz,h'⟩ := hik
  have hxu := P.tri (T.small _ hj _ hx _ hv) (P.symm h)
  have hwy := P.tri h' (T.small _ hk _ hz _ hy)
  refine P.mono (P.tri (P.tri hxu (T.small _ hi _ hu _ hw)) hwy) ?_
  rw [sum_insert (by simp [hij',hik']),sum_insert (by simp [hjk]),sum_singleton]
  linarith

private theorem close_degree (hr : r ⊆ T.s) (hg : ∀ t ⊆ r, ¬T.gain t)
    (hi : i ∈ r) : (r.filter fun j => i ≠ j ∧ T.close i j).card ≤ 2 := by
  let N := r.filter fun j => i ≠ j ∧ T.close i j
  have hn : i ∉ N := by simp [N]
  let S := insert i N
  have hs : S ⊆ r := insert_subset hi (filter_subset ..)
  have hss := hs.trans hr
  have ha : i ∈ S := mem_insert_self ..
  have hclose (j) (hj : j ∈ S) : T.close i j := by
    rcases mem_insert.mp hj with rfl|hj
    · obtain ⟨x,hx⟩ := T.ne _ (hr hi)
      exact T.close_of_touch ⟨_,hx,hx⟩
    · exact (mem_filter.mp hj).2.2
  change N.card ≤ 2
  by_contra! hbig
  have hsize : 4 ≤ S.card := by
    unfold S
    rw [card_insert_of_notMem hn]
    omega
  have hl : 1 < T.s.card := by have := card_le_card hss; omega
  have hsum : 32*L ≤ ∑ a ∈ S, T.m a :=
    (T.large hl _ (hr hi)).trans (single_le_sum (fun a h => T.mass _ (hss h)) ha)
  apply hg S hs
  refine ⟨⟨_,ha⟩, min (400*L) ((∑ a ∈ S, T.m a) - L),
    le_min (by linarith [T.pos]) (by linarith [T.pos]), min_le_left .., ?_,
    le_sub_iff_add_le.mp (min_le_right ..)⟩
  rintro x ⟨j,hj,hx⟩ y ⟨k,hk,hy⟩
  let A : Finset J := {i,j,k}
  have hA : A ⊆ S := insert_subset ha (insert_subset hj (singleton_subset_iff.mpr hk))
  have hcard : A.card ≤ 3 := by
    have := card_insert_le i ({j,k} : Finset J)
    have := card_insert_le j ({k} : Finset J)
    have := card_singleton k
    unfold A
    omega
  have hnear := T.three_tiles (hr hi) (hss hj) (hss hk) (hclose _ hj) (hclose _ hk) hx hy
  apply P.mono hnear
  apply le_min
  · have hb := sum_le_card_nsmul A T.m (129 * L)
      (fun a h => T.tile_le hr hg (hs (hA h)))
    rw [nsmul_eq_mul] at hb
    have hu := mul_le_mul_of_nonneg_right (show (A.card : ℝ) ≤ 3 by exact_mod_cast hcard)
      (show 0 ≤ 129*L by linarith [T.pos])
    change (∑ a ∈ A, T.m a) + 4*L ≤ 400*L
    linarith [T.pos]
  · obtain ⟨l,hlS,hlA⟩ := exists_mem_notMem_of_card_lt_card
      (show A.card < S.card by omega)
    have h := sum_le_sum_of_subset_of_nonneg (insert_subset hlS hA)
      (f := T.m) (fun a ha _ => T.mass _ (hss ha))
    rw [sum_insert hlA] at h
    change (∑ a ∈ A, T.m a) + 4*L ≤ _
    linarith [T.large hl l (hss hlS), T.pos]

private theorem touch_le (hr : r ⊆ T.s) (hg : ∀ t ⊆ r, ¬T.gain t) (hi : i ∈ r) :
    (r.filter (fun j => i ≠ j ∧ touch T.c i j)).card ≤ 2 := by
  refine (card_le_card ?_).trans (T.close_degree hr hg hi)
  intro j hj
  obtain ⟨hj,hn,h⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨hj,hn,T.close_of_touch h⟩

private theorem extra_neighbor (hr : r ⊆ T.s) (hg : ∀ t ⊆ r, ¬T.gain t)
    (hi : i ∈ r) (hj : j ∈ r) (hij : T.close i j)
    (hne : i ≠ j) (ht : ¬touch T.c i j) :
    (r.filter (fun k => i ≠ k ∧ touch T.c i k)).card ≤ 1 := by
  let u := r.filter (fun k => i ≠ k ∧ touch T.c i k)
  have hnot : j ∉ u := fun h => ht (mem_filter.mp h).2.2
  have hsub : insert j u ⊆ r.filter (fun k => i ≠ k ∧ T.close i k) := by
    intro k hk
    rcases mem_insert.mp hk with rfl|hk
    · exact mem_filter.mpr ⟨hj,hne,hij⟩
    · obtain ⟨hk,hne,h⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨hk,hne,T.close_of_touch h⟩
  have h := (card_le_card hsub).trans (T.close_degree hr hg hi)
  rw [card_insert_of_notMem hnot] at h
  change u.card ≤ 1
  omega

private theorem at_boundary (r : Finset J) (hi : i ∈ T.s) (hj : j ∈ T.s)
    (hn : j ∉ r) (h : T.close i j) : i ∈ T.halo r ∧ j ∈ T.halo r := by
  obtain ⟨x,hx,y,hy,hxy⟩ := h
  constructor
  · exact mem_filter.mpr ⟨hi,j,hj,hn,x,hx,y,hy,P.mono hxy (by linarith [T.pos])⟩
  · exact mem_filter.mpr ⟨hj,j,hj,hn,y,hy,y,hy,P.mono (P.refl _) (by linarith [T.pos])⟩

private theorem boundary_count (hh : (∑ i ∈ T.halo r, T.m i) ≤ 1257*M)
    {a : Finset J} (ha : a ⊆ T.halo r) : (a.card : ℝ)*L ≤ 1257*M + L := by
  have hs : T.halo r ⊆ T.s := filter_subset ..
  by_cases h : 1 < T.s.card
  · have hsum : (∑ _i ∈ a, L) ≤ ∑ i ∈ T.halo r, T.m i :=
      (sum_le_sum (s := a) (f := fun _ => L) (g := T.m)
        (fun i hi => by linarith [T.large h _ (hs (ha hi)),T.pos])).trans
        (sum_le_sum_of_subset_of_nonneg ha (fun i hi _ => T.mass _ (hs hi)))
    rw [sum_const,nsmul_eq_mul] at hsum
    linarith [T.pos]
  · have hc : (a.card : ℝ) ≤ 1 := by
      exact_mod_cast ((card_le_card (ha.trans hs)).trans (le_of_not_gt h))
    linarith [mul_le_mul_of_nonneg_right hc T.pos.le,T.nn]

/-- The residual tiles are paths or cycles in the touching graph.
Outside the halo and the path ends, a close pair is either equal
or touching. -/
theorem residual (r : Finset J) (hr : r ⊆ T.s) (hg : ∀ t ⊆ r, ¬T.gain t)
    (hh : (∑ i ∈ T.halo r, T.m i) ≤ 1257*M) :
    ∃ W ⊆ T.s, (∑ i ∈ W, T.m i) ≤ 1000000*(M+L) ∧
      (∀ i ∈ r, T.nb r i ⊆ r ∧ i ∈ T.nb r i ∧ (T.nb r i).card ≤ 3) ∧
      (∀ i ∈ r, T.m i ≤ 129*L) ∧
      ∀ i ∈ T.s, ∀ j ∈ T.s, T.close i j →
        (i ∈ W ∧ j ∈ W) ∨ (i ∈ r ∧ j ∈ T.nb r i) := by
  let B := r ∩ T.halo r
  let ends := r.filter fun i => (r.filter (fun j => i ≠ j ∧ touch T.c i j)).card ≤ 1
  have hbd : ∀ i ∈ r, ∀ j ∈ T.s, j ∉ r → touch T.c i j → i ∈ B := by
    intro i hi j hj hn ht
    exact mem_inter.mpr ⟨hi,(T.at_boundary r (hr hi) hj hn (T.close_of_touch ht)).1⟩
  have ht : ∀ i ∈ r, (r.filter fun j => i ≠ j ∧ touch T.c i j).card ≤ 2 :=
    fun _ hi => T.touch_le hr hg hi
  have he : ends.card ≤ 2 * B.card + 2 :=
    leaves_le T.conn r B hr inter_subset_left hbd ht
  have hhs : T.halo r ⊆ T.s := filter_subset ..
  have hes : ends ⊆ r := filter_subset ..
  refine ⟨T.halo r ∪ ends, union_subset hhs (hes.trans hr),?_,?_,
    fun _ hi => T.tile_le hr hg hi,?_⟩
  · have hb := T.boundary_count hh (a := B) inter_subset_right
    have hcl : (ends.card : ℝ)*L ≤ 2*(1257*M+L)+2*L := by
      have hc : (ends.card : ℝ) ≤ 2*B.card + 2 := by exact_mod_cast he
      linarith [mul_le_mul_of_nonneg_right hc T.pos.le]
    have hu := sum_le_card_nsmul ends T.m (129*L)
      (fun _ hi => T.tile_le hr hg (hes hi))
    rw [nsmul_eq_mul] at hu
    have h₀ : 0 ≤ ∑ i ∈ T.halo r ∩ ends, T.m i :=
      sum_nonneg (fun _ hi => T.mass _ (hhs (mem_inter.mp hi).1))
    linarith [sum_union_inter (s₁ := T.halo r) (s₂ := ends) (f := T.m), T.nn,T.pos]
  · intro i hi
    refine ⟨filter_subset ..,mem_filter.mpr ⟨hi,.inl rfl⟩,?_⟩
    have hsub : T.nb r i ⊆ insert i (r.filter fun j => i ≠ j ∧ touch T.c i j) := by
      intro j hj
      obtain ⟨hj,h⟩ := mem_filter.mp hj
      by_cases hne : i = j
      · exact mem_insert.mpr (.inl hne.symm)
      · exact mem_insert_of_mem (mem_filter.mpr ⟨hj,hne,h.resolve_left hne⟩)
    exact (card_le_card hsub).trans ((card_insert_le ..).trans (Nat.add_le_add_right (ht i hi) _))
  · intro i hi j hj hclose
    by_cases hir : i ∈ r
    · by_cases hjr : j ∈ r
      · by_cases ht : i = j ∨ touch T.c i j
        · exact .inr ⟨hir,mem_filter.mpr ⟨hjr,ht⟩⟩
        obtain ⟨hne,hnt⟩ := not_or.mp ht
        have hint := T.extra_neighbor hr hg hir hjr hclose hne hnt
        have hjnt := T.extra_neighbor hr hg hjr hir (T.close_symm hclose) (Ne.symm hne)
          (fun h => hnt h.swap)
        exact .inl ⟨mem_union_right _ (mem_filter.mpr ⟨hir,hint⟩),
          mem_union_right _ (mem_filter.mpr ⟨hjr,hjnt⟩)⟩
      · obtain ⟨ha,hb⟩ := T.at_boundary r hi hj hjr hclose
        exact .inl ⟨mem_union_left _ ha,mem_union_left _ hb⟩
    · obtain ⟨ha,hb⟩ := T.at_boundary r hj hi hir (T.close_symm hclose)
      exact .inl ⟨mem_union_left _ hb,mem_union_left _ ha⟩

end ThinTrees.LS.Coarse
