module

public import specialized_le_solomon.Parts

@[expose] public section

/-! Coarsening the cluster tree. First merge adjacent small pieces,
then attach all remaining small pieces to large neighbours. -/
noncomputable section
namespace ThinTrees.LS
open Finset
open scoped Classical
variable {X I J K : Type} {s : Finset I} {c : I → Set X} {m : I → ℝ}
  {P : Space X} {t : Finset J} {p : J → Finset I}

theorem dis_of_unique {t : Finset J} {p : J → Finset I}
    (h : ∀ a ∈ t, ∀ b ∈ t, ∀ i ∈ p a, i ∈ p b → a = b) :
    (t : Set J).PairwiseDisjoint p := by
  intro a ha b hb hn
  exact disjoint_left.mpr fun i hi hj => hn (h _ ha _ hb i hi hj)

theorem unique_of_dis {t : Finset J} {p : J → Finset I}
    (h : (t : Set J).PairwiseDisjoint p) {a b : J} {i : I}
    (ha : a ∈ t) (hb : b ∈ t) (hi : i ∈ p a) (hj : i ∈ p b) : a = b :=
  h.elim ha hb (fun d => disjoint_left.mp d hi hj)

theorem Split.combine {u : Finset K} {q : K → Finset J}
    (hp : Split s t p) (hq : Split t u q) :
    Split s u (fun k => (q k).biUnion p) := by
  constructor
  · intro a ha
    obtain ⟨j,hj⟩ := hq.ne _ ha
    obtain ⟨i,hi⟩ := hp.ne _ (hq.sub _ ha hj)
    exact ⟨i,mem_biUnion.mpr ⟨_,hj,hi⟩⟩
  · intro a ha i hi
    obtain ⟨j,hj,hij⟩ := mem_biUnion.mp hi
    exact hp.sub _ (hq.sub _ ha hj) hij
  · apply dis_of_unique
    intro a ha b hb i hi hj
    obtain ⟨l,hl,hil⟩ := mem_biUnion.mp hi
    obtain ⟨k,hk,hik⟩ := mem_biUnion.mp hj
    obtain rfl := unique_of_dis hp.dis (hq.sub _ ha hl) (hq.sub _ hb hk) hil hik
    exact unique_of_dis hq.dis ha hb hl hk
  · intro i hi
    obtain ⟨j,hj,hij⟩ := hp.all _ hi
    obtain ⟨a,ha,hja⟩ := hq.all _ hj
    exact ⟨_,ha,mem_biUnion.mpr ⟨_,hja,hij⟩⟩

theorem cells_flat (t : Finset J) (p : J → Finset I) (c : I → Set X) :
    cells (t.biUnion p) c = cells t (fun j => cells (p j) c) := by
  ext x
  constructor
  · rintro ⟨i,hi,hx⟩
    obtain ⟨j,hj,hij⟩ := mem_biUnion.mp hi
    exact ⟨_,hj,_,hij,hx⟩
  · rintro ⟨j,hj,i,hi,hx⟩
    exact ⟨_,mem_biUnion.mpr ⟨_,hj,hi⟩,hx⟩

theorem Linked.flatten (h : Linked t (fun j => cells (p j) c))
    (hl : ∀ j ∈ t, Linked (p j) c) : Linked (t.biUnion p) c := by
  apply linked_of_spread
  intro Q a ha qa step b hb
  have go : ∀ j ∈ t, ∀ i ∈ p j, Q i → ∀ k ∈ p j, Q k := fun j hj _ hi q =>
    (hl j hj).spread Q hi q (fun u hu v hv =>
      step _ (mem_biUnion.mpr ⟨_,hj,hu⟩) _ (mem_biUnion.mpr ⟨_,hj,hv⟩))
  obtain ⟨i,hi,hai⟩ := mem_biUnion.mp ha
  obtain ⟨j,hj,hbj⟩ := mem_biUnion.mp hb
  refine h.spread (fun l => ∀ k ∈ p l, Q k) hi (go _ hi _ hai qa) ?_ j hj b hbj
  rintro k hk l hll ⟨x,⟨r,hr,hrx⟩,v,hv,hvx⟩ hq
  exact go _ hll _ hv (step r (mem_biUnion.mpr ⟨_,hk,hr⟩) v
    (mem_biUnion.mpr ⟨_,hll,hv⟩) ⟨_,hrx,hvx⟩ (hq _ hr))

theorem coalitions {T : ℝ} (ht : 0 < T) (c : I → Set X)
    (hm : ∀ i ∈ s, 0 ≤ m i ∧ m i ≤ T) :
    ∃ q : Finset (Finset I), Split s q id ∧
      (∀ u ∈ q, Linked u c ∧ (∑ i ∈ u, m i) ≤ 2*T) ∧
      ∀ u ∈ q, ∀ v ∈ q, u ≠ v → touch (fun a => cells a c) u v →
        (∑ i ∈ u, m i) < T → T ≤ (∑ i ∈ v, m i) := by
  let good (q : Finset (Finset I)) := Split s q id ∧
    ∀ u ∈ q, Linked u c ∧ (∑ i ∈ u, m i) ≤ 2*T
  have init : good (s.image fun i => {i}) := by
    constructor
    · constructor
      · simp
      · simp
      · apply dis_of_unique; simp_all
      · intro i hi; exact ⟨{i},mem_image_of_mem _ hi,mem_singleton_self _⟩
    · intro u hu
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
      exact ⟨linked_single _,by rw [sum_singleton]; linarith [(hm i hi).2]⟩
  have mem (q) (hq : good q) : q ∈ s.powerset.powerset.filter good :=
    mem_filter.mpr ⟨mem_powerset.mpr fun a ha => mem_powerset.mpr (hq.1.sub _ ha),hq⟩
  obtain ⟨q,hq,hmin⟩ := exists_min_image _ Finset.card ⟨_,mem _ init⟩
  obtain ⟨hs,hl⟩ := (mem_filter.mp hq).2
  refine ⟨q,hs,hl,?_⟩
  intro u hu v hv huv htouch hmu
  by_contra! hmv
  let w := (q.erase u).erase v
  have hv' := mem_erase.mpr ⟨huv.symm,hv⟩
  have sub : w ⊆ q := fun _ h => mem_of_mem_erase (mem_of_mem_erase h)
  have dis (a) (ha : a ∈ w) : Disjoint a (u ∪ v) := by
    rw [disjoint_union_right]
    exact ⟨hs.dis (sub ha) hu (mem_erase.mp (mem_of_mem_erase ha)).1,
      hs.dis (sub ha) hv (mem_erase.mp ha).1⟩
  have ok : good (insert (u ∪ v) w) := by
    refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
    · intro a ha
      rcases mem_insert.mp ha with rfl|ha
      · exact (hs.ne u hu).mono subset_union_left
      exact hs.ne _ (sub ha)
    · intro a ha
      rcases mem_insert.mp ha with rfl|ha
      · exact union_subset (hs.sub u hu) (hs.sub v hv)
      exact hs.sub _ (sub ha)
    · intro a ha b hb hn
      rcases mem_insert.mp ha with rfl|ha <;> rcases mem_insert.mp hb with rfl|hb
      · exact (hn rfl).elim
      · exact (dis b hb).symm
      · exact dis a ha
      · exact hs.dis (sub ha) (sub hb) hn
    · intro i hi
      obtain ⟨a,ha,hia⟩ := hs.all i hi
      by_cases h : a = u
      · subst a; exact ⟨_,mem_insert_self ..,mem_union_left v hia⟩
      by_cases h' : a = v
      · subst a; exact ⟨_,mem_insert_self ..,mem_union_right u hia⟩
      exact ⟨_,mem_insert_of_mem (mem_erase.mpr ⟨h',mem_erase.mpr ⟨h,ha⟩⟩),hia⟩
    · intro a ha
      rcases mem_insert.mp ha with rfl|ha
      · refine ⟨(hl _ hu).1.join (hl _ hv).1 htouch,?_⟩
        rw [sum_union (show Disjoint u v from hs.dis hu hv huv)]
        linarith
      exact hl _ (sub ha)
  have eq : w.card = q.card - 1 - 1 := by
    unfold w; rw [card_erase_of_mem hv',card_erase_of_mem hu]
  have : 1 < q.card := one_lt_card.mpr ⟨_,hu,_,hv,huv⟩
  have le := (hmin _ (mem _ ok)).trans (card_insert_le _ w)
  omega


theorem fiber_split [DecidableEq J] (s : Finset I) (t : Finset J) (f : I → J)
    (hf : ∀ i ∈ s, f i ∈ t) (hg : ∀ j ∈ t, ∃ i ∈ s, f i = j) :
    Split s t (fun j => s.filter (fun i => f i = j)) := by
  refine ⟨?_,fun j _ => filter_subset _ _,?_,?_⟩
  · intro j hj
    obtain ⟨i,hi,he⟩ := hg _ hj
    exact ⟨_,mem_filter.mpr ⟨hi,he⟩⟩
  · apply dis_of_unique
    exact fun _ _ _ _ _ hi hj => (mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2
  · exact fun i hi => ⟨_,hf i hi,mem_filter.mpr ⟨hi,rfl⟩⟩

theorem balanced {T : ℝ} (ht : 0 < T) (_hs : s.Nonempty) (hc : Linked s c)
    (hne : ∀ i ∈ s, (c i).Nonempty)
    (hm : ∀ i ∈ s, 0 ≤ m i ∧ m i ≤ T) (hd : ∀ i ∈ s, P.Small (c i) (m i)) :
    ∃ (t : Finset (Finset I)) (p : Finset I → Finset I), Split s t p ∧
      (∀ j ∈ t, Linked (p j) c) ∧ (∀ j ∈ t, P.Small (cells (p j) c) (4*T)) ∧
      (1 < t.card → ∀ j ∈ t, T ≤ ∑ i ∈ p j, m i) := by
  obtain ⟨q,hq,hsize,hsep⟩ := coalitions ht c hm
  let C := fun j : Finset I => cells j c
  let w := fun j : Finset I => ∑ i ∈ j, m i
  have hsmall (j) (hj : j ∈ q) : P.Small (C j) (w j) :=
    (hsize _ hj).1.small (fun _ hi => (hm _ (hq.sub _ hj hi)).1)
      (fun _ hi => hd _ (hq.sub _ hj hi))
  have hconn : Linked q C := hq.linked hc hne
  by_cases hsingle : q.card ≤ 1
  · refine ⟨q,id,hq,fun j hj => (hsize j hj).1,?_,fun h => (not_lt.mpr hsingle h).elim⟩
    exact fun j hj x hx y hy => P.mono (hsmall j hj x hx y hy)
      (by unfold w; linarith [(hsize _ hj).2])
  let t := q.filter (fun j => T ≤ w j)
  have find (j) (hj : j ∈ q) : ∃ a ∈ t, (a = j ∨ (w j < T ∧ touch C j a)) := by
    by_cases hjt : T ≤ w j
    · exact ⟨_,mem_filter.mpr ⟨hj,hjt⟩,Or.inl rfl⟩
    have neq : {j} ≠ q := fun h => hsingle (by rw [← h,card_singleton])
    obtain ⟨k,hk,a,ha,hne',hc'⟩ := hconn {j} (singleton_subset_iff.mpr hj)
      (singleton_nonempty j) neq
    obtain rfl := mem_singleton.mp hk
    exact ⟨a,mem_filter.mpr ⟨ha,hsep _ hj _ ha
      (fun eq => hne' (mem_singleton.mpr eq.symm)) hc' (lt_of_not_ge hjt)⟩,
      Or.inr ⟨lt_of_not_ge hjt,hc'⟩⟩
  choose! f hf he using find
  have fix (a) (ha : a ∈ t) : f a = a :=
    (he _ (mem_filter.mp ha).1).resolve_right fun h => not_lt.mpr (mem_filter.mp ha).2 h.1
  let g := fun a => q.filter (fun j => f j = a)
  have hg : Split q t g := fiber_split q t f hf
    (fun a ha => ⟨_,(mem_filter.mp ha).1,fix a ha⟩)
  have center (a) (ha : a ∈ t) : a ∈ g a :=
    mem_filter.mpr ⟨(mem_filter.mp ha).1,fix _ ha⟩
  have star {a j} (hj : j ∈ g a) : a = j ∨ (w j < T ∧ touch C j a) := by
    obtain ⟨hjq,hja⟩ := mem_filter.mp hj
    exact hja ▸ he _ hjq
  refine ⟨t,_,hq.combine hg,?_,?_,?_⟩
  · intro a ha
    apply Linked.flatten _ (fun j hj => (hsize j (hg.sub _ ha hj)).1)
    apply linked_of_spread
    intro Q j hj qj step k hk
    have qa : Q a := by
      rcases star hj with rfl|h
      · exact qj
      exact step _ hj _ (center _ ha) h.2 qj
    rcases star hk with rfl|h
    · exact qa
    exact step _ (center _ ha) _ hk h.2.swap qa
  · intro a ha
    rw [cells_flat]
    have loc : ∀ x ∈ cells (g a) C, ∃ y ∈ C a, P.near x y T := by
      rintro x ⟨j,hj,hx⟩
      rcases star hj with eq|⟨hjt,y,hy,hy'⟩
      · exact ⟨x,eq.symm ▸ hx,P.mono (P.refl x) ht.le⟩
      exact ⟨y,hy',P.mono (hsmall j (hg.sub _ ha hj) x hx y hy) hjt.le⟩
    intro x hx y hy
    obtain ⟨u,hu,hxu⟩ := loc _ hx
    obtain ⟨v,hv,hyv⟩ := loc _ hy
    have haq := (mem_filter.mp ha).1
    exact P.mono (P.tri hxu (P.tri (hsmall a haq _ hu _ hv) (P.symm hyv)))
      (by unfold w; linarith [(hsize _ haq).2])
  · intro _ a ha
    have sub : a ⊆ (g a).biUnion id := fun i hi => mem_biUnion.mpr ⟨a,center a ha,hi⟩
    exact (mem_filter.mp ha).2.trans (sum_le_sum_of_subset_of_nonneg sub
      (fun i hi _ => (hm i ((hq.combine hg).sub a ha hi)).1))

end ThinTrees.LS
