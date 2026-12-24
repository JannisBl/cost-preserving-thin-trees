module

public import specialized_le_solomon.Basic

@[expose] public section

/-! Partitions and the connected cluster graph. A vertex of the quotient
represents the union of the cells of its children. -/
noncomputable section
namespace ThinTrees.LS
open Finset
open scoped Classical
variable {I J X K : Type} {s : Finset I} {c : I → Set X}

theorem touch.swap {i j : I} (h : touch c i j) : touch c j i := by
  obtain ⟨x,hx,hy⟩ := h
  exact ⟨x,hy,hx⟩

theorem Linked.spread (hc : Linked s c) (Q : I → Prop)
    {a : I} (ha : a ∈ s) (hq : Q a)
    (step : ∀ i ∈ s, ∀ j ∈ s, touch c i j → Q i → Q j) :
    ∀ j ∈ s, Q j := by
  have h : s.filter Q = s := by
    by_contra hn
    obtain ⟨i,hi,j,hj,hne,ht⟩ := hc _ (filter_subset Q s)
      ⟨a,mem_filter.mpr ⟨ha,hq⟩⟩ hn
    exact hne (mem_filter.mpr ⟨hj,step _ (mem_filter.mp hi).1 j hj ht (mem_filter.mp hi).2⟩)
  exact fun j hj => (mem_filter.mp (show j ∈ s.filter Q by rwa [h])).2

theorem linked_of_spread (h : ∀ Q : I → Prop, ∀ a ∈ s, Q a →
    (∀ i ∈ s, ∀ j ∈ s, touch c i j → Q i → Q j) → ∀ j ∈ s, Q j) : Linked s c := by
  intro t ht hn hne
  by_contra! he
  obtain ⟨a,ha⟩ := hn
  exact hne (Subset.antisymm ht (fun j hj => h (· ∈ t) a (ht ha) ha
    (fun i _ k hk htouch hi => by_contra fun hn => he i hi k hk hn htouch) j hj))

theorem cells_mono {t : Finset I} (h : t ⊆ s) : cells t c ⊆ cells s c := by
  rintro x ⟨i,hi,hx⟩
  exact ⟨i,h hi,hx⟩

theorem Linked.join {u v : Finset I} (hu : Linked u c) (hv : Linked v c)
    (h : ∃ x, x ∈ cells u c ∧ x ∈ cells v c) : Linked (u ∪ v) c := by
  obtain ⟨x,⟨i,hi,hx⟩,j,hj,hy⟩ := h
  apply linked_of_spread
  intro Q a ha hqa step
  have lift : ∀ t ⊆ u ∪ v, Linked t c → ∀ b ∈ t, Q b → ∀ k ∈ t, Q k :=
    fun _ sub lk _ hb q => lk.spread Q hb q
      (fun b hb k hk => step b (sub hb) k (sub hk))
  have U := lift _ subset_union_left hu
  have V := lift _ subset_union_right hv
  have q : Q i := by
    rcases mem_union.mp ha with h|h
    · exact U a h hqa i hi
    · exact step j (mem_union_right _ hj) i (mem_union_left _ hi) ⟨x,hy,hx⟩ (V a h hqa j hj)
  intro k hk
  rcases mem_union.mp hk with h|h
  · exact U i hi q k h
  · exact V j hj (step i (mem_union_left _ hi) j (mem_union_right _ hj) ⟨x,hx,hy⟩ q) k h

theorem linked_single (i : I) : Linked {i} c := by
  apply linked_of_spread
  simp

theorem Linked.small {P : Space X} (hc : Linked s c) {m : I → ℝ}
    (hm : ∀ i ∈ s, 0 ≤ m i) (hd : ∀ i ∈ s, P.Small (c i) (m i)) :
    P.Small (cells s c) (∑ i ∈ s, m i) := by
  rintro a ⟨i,hi,ha⟩ b ⟨j,hj,hb⟩
  -- Grow a connected set, with the distance to every covered point
  -- bounded by the total mass of the set constructed so far.
  let ok (t : Finset I) := i ∈ t ∧ ∀ x ∈ cells t c, P.near a x (∑ l ∈ t, m l)
  have hinit : ok {i} := by
    refine ⟨mem_singleton_self _,?_⟩
    rintro y ⟨l,hl,hy⟩
    obtain rfl := mem_singleton.mp hl
    simpa using hd _ hi a ha y hy
  obtain ⟨t,ht,hmax⟩ := exists_max_image (s.powerset.filter ok) Finset.card
    ⟨{i},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hi),hinit⟩⟩
  obtain ⟨hts,hit,hnear⟩ := mem_filter.mp ht
  have sub := mem_powerset.mp hts
  by_cases he : t = s
  · subst t; exact hnear b ⟨_,hj,hb⟩
  obtain ⟨k,hk,l,hl,hn,y,hy,hyl⟩ := hc t sub ⟨i,hit⟩ he
  have hg : ok (insert l t) := by
    refine ⟨mem_insert_of_mem hit,?_⟩
    rintro z ⟨u,hu,hz⟩
    rw [sum_insert hn, add_comm]
    rcases mem_insert.mp hu with he|hu
    · subst u
      exact P.tri (hnear _ ⟨_,hk,hy⟩) (hd _ hl _ hyl _ hz)
    exact P.mono (hnear _ ⟨_,hu,hz⟩) (le_add_of_nonneg_right (hm _ hl))
  have hh := hmax (insert l t) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hl sub),hg⟩)
  rw [card_insert_of_notMem hn] at hh
  omega

structure Split (s : Finset I) (t : Finset J) (p : J → Finset I) : Prop where
  ne : ∀ j ∈ t, (p j).Nonempty
  sub : ∀ j ∈ t, p j ⊆ s
  dis : (t : Set J).PairwiseDisjoint p
  all : ∀ i ∈ s, ∃ j ∈ t, i ∈ p j

namespace Split
variable {t : Finset J} {p : J → Finset I} (h : Split s t p)
include h
theorem flat : t.biUnion p = s := by
  ext i
  exact mem_biUnion.trans ⟨fun ⟨j,hj,hi⟩ => h.sub _ hj hi,h.all _⟩

theorem total (m : I → ℝ) : (∑ j ∈ t, ∑ i ∈ p j, m i) = ∑ i ∈ s, m i := by
  rw [← sum_biUnion h.dis,h.flat]

theorem cover (c : I → Set X) : cells t (fun j => cells (p j) c) = cells s c := by
  ext x
  constructor
  · rintro ⟨j,hj,i,hi,hx⟩
    exact ⟨i,h.sub _ hj hi,hx⟩
  · rintro ⟨i,hi,hx⟩
    obtain ⟨j,hj,hij⟩ := h.all _ hi
    exact ⟨j,hj,i,hij,hx⟩

theorem linked (hc : Linked s c) (hn : ∀ i ∈ s, (c i).Nonempty) :
    Linked t (fun j => cells (p j) c) := by
  apply linked_of_spread
  intro Q a ha qa step b hb
  obtain ⟨i,hi⟩ := h.ne _ ha
  obtain ⟨k,hk⟩ := h.ne _ hb
  have ks := h.sub _ hb hk
  obtain ⟨j,hj,hkj,hq⟩ := hc.spread (fun i => ∃ j ∈ t, i ∈ p j ∧ Q j)
    (h.sub _ ha hi) ⟨_,ha,hi,qa⟩ (by
      rintro u _ v hv ⟨x,hx,hy⟩ ⟨j,hj,hu,q⟩
      obtain ⟨l,hl,hvl⟩ := h.all _ hv
      exact ⟨l,hl,hvl,step j hj l hl ⟨x,⟨_,hu,hx⟩,_,hvl,hy⟩ q⟩) k ks
  obtain ⟨x,hx⟩ := hn k ks
  exact step j hj b hb ⟨x,⟨_,hkj,hx⟩,_,hk,hx⟩ hq

end Split
end ThinTrees.LS
