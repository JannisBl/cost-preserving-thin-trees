module

public import specialized_le_solomon.Coarse

@[expose] public section

/-!
# Selecting profitable cores and paying for their surroundings

Take a maximal disjoint family of sets saving at least one scale unit.
The first application of the potential budget bounds their number.
Attach each nearby tile to one such core, preserving membership on the
cores themselves. A second application bounds the mass of this entire
neighborhood, including tiles assigned to the cores.
-/

noncomputable section
namespace ThinTrees.LS.Coarse
open Finset
open scoped Classical

variable {X J : Type} {P : Space X} {L M : ℝ} (T : Coarse P J L M)

private theorem pack_gains :
    ∃ q : Finset (Finset J), (∀ a ∈ q, a ⊆ T.s ∧ T.gain a) ∧
      (q : Set (Finset J)).PairwiseDisjoint id ∧
      ∀ t ⊆ T.s \ q.biUnion id, ¬ T.gain t := by
  let g := T.s.powerset.filter T.gain
  let packs := g.powerset.filter fun q : Finset (Finset J) => (q : Set (Finset J)).PairwiseDisjoint id
  obtain ⟨q,hq,hmax⟩ := packs.exists_max_image Finset.card ⟨∅,by simp [packs]⟩
  obtain ⟨hsub,hd⟩ := mem_filter.mp hq
  have hgood (a) (ha : a ∈ q) : a ⊆ T.s ∧ T.gain a := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp (mem_powerset.mp hsub ha)
    exact ⟨mem_powerset.mp h₁,h₂⟩
  refine ⟨q,hgood,hd,?_⟩
  intro t ht hgt
  obtain ⟨i,hi⟩ := hgt.1
  have hnot : t ∉ q := fun h => (mem_sdiff.mp (ht hi)).2 (mem_biUnion.mpr ⟨t,h,hi⟩)
  have hd' : (↑(insert t q) : Set (Finset J)).PairwiseDisjoint id := by
    rw [coe_insert]
    apply hd.insert
    intro a ha _
    exact disjoint_left.mpr fun j hj hj' =>
      (mem_sdiff.mp (ht hj)).2 (mem_biUnion.mpr ⟨_,ha,hj'⟩)
  have htg : t ∈ g := mem_filter.mpr ⟨mem_powerset.mpr (ht.trans sdiff_subset),hgt⟩
  have h := hmax _ (mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset htg (mem_powerset.mp hsub)),hd'⟩)
  rw [card_insert_of_notMem hnot] at h
  omega

private theorem pack_card {q : Finset (Finset J)}
    (hg : ∀ a ∈ q, a ⊆ T.s ∧ T.gain a)
    (hd : (q : Set (Finset J)).PairwiseDisjoint id) :
    q.card * L ≤ M := by
  choose! d h₀ h₁ hsmall hsave using fun a ha => (hg a ha).2.2
  have hpay := T.pay _ q id d (fun a ha => (hg a ha).1) (fun a ha => (hg a ha).2.1) hd
    (fun a ha => ⟨h₀ a ha, by linarith [h₁ a ha,T.pos], hsmall a ha⟩)
  have hsum : (∑ _a ∈ q, L) ≤ ∑ a ∈ q, ((∑ i ∈ a, T.m i) - d a) :=
    sum_le_sum fun a ha => by linarith [hsave a ha]
  rw [sum_const,nsmul_eq_mul] at hsum
  exact hsum.trans hpay

private theorem halo_mass {q : Finset (Finset J)}
    (hg : ∀ a ∈ q, a ⊆ T.s ∧ T.gain a)
    (hd : (q : Set (Finset J)).PairwiseDisjoint id) :
    (∑ i ∈ T.halo (T.s \ q.biUnion id), T.m i) ≤ 1257*M := by
  let r := T.s \ q.biUnion id
  let H := T.halo r
  have hs : H ⊆ T.s := filter_subset _ _
  have hp := T.pos
  have hh (i : J) (hi : i ∈ H) : ∃ a ∈ q,
      (∀ t ∈ q, i ∈ t → a = t) ∧ ∀ x ∈ T.c i, ∃ y ∈ cells a T.c, P.near x y (328*L) := by
    by_cases hc : ∃ a ∈ q, i ∈ a
    · obtain ⟨a,ha,hia⟩ := hc
      exact ⟨a,ha,fun _ ht hit => unique_of_dis hd ha ht hia hit,
        fun x hx => ⟨x,⟨_,hia,hx⟩,P.mono (P.refl x) (by positivity)⟩⟩
    obtain ⟨hi',j,hj,hjr,u,hu,y,hy,huy⟩ := mem_filter.mp hi
    have hjc : j ∈ q.biUnion id := by
      by_contra h
      exact hjr (mem_sdiff.mpr ⟨hj,h⟩)
    obtain ⟨a,ha,hja⟩ := mem_biUnion.mp hjc
    exact ⟨a,ha,fun t ht hit => (hc ⟨t,ht,hit⟩).elim,fun x hx =>
      ⟨y,⟨_,hja,hy⟩,P.mono (P.tri (T.diam i hi' _ hx _ hu) huy) (by linarith)⟩⟩
  choose! f hf hfix hnear using hh
  have covers (a) (ha : a ∈ q) : ∃ i ∈ H, f i = a := by
    obtain ⟨i,hi⟩ := (hg a ha).2.1
    have his := (hg a ha).1 hi
    obtain ⟨x,hx⟩ := T.ne i his
    have hout : i ∉ r := fun h => (mem_sdiff.mp h).2 (mem_biUnion.mpr ⟨_,ha,hi⟩)
    have hiH : i ∈ H :=
      mem_filter.mpr ⟨his,i,his,hout,x,hx,x,hx,P.mono (P.refl x) (by positivity)⟩
    exact ⟨_,hiH,hfix _ hiH _ ha hi⟩
  let p := fun a => H.filter fun i => f i = a
  have split : Split H q p := fiber_split H q f hf covers
  have dia (a) (ha : a ∈ q) : P.Small (cells (p a) T.c) (1256*L) := by
    have close : ∀ x ∈ cells (p a) T.c, ∃ y ∈ cells a T.c, P.near x y (328*L) := by
      rintro x ⟨i,hi,hx⟩
      obtain ⟨hiH, rfl⟩ := mem_filter.mp hi
      exact hnear i hiH _ hx
    obtain ⟨d,_,hd',hdia,_⟩ := (hg a ha).2.2
    intro x hx z hz
    obtain ⟨u,hu,hxu⟩ := close x hx
    obtain ⟨v,hv,hzv⟩ := close z hz
    exact P.mono (P.tri hxu (P.tri (hdia u hu v hv) (P.symm hzv))) (by linarith)
  have hpay := T.pay _ q p (fun _ => 1256*L)
    (fun a ha => (split.sub _ ha).trans hs) split.ne split.dis
    (fun a ha => ⟨by positivity,by linarith,dia a ha⟩)
  rw [sum_sub_distrib, split.total, sum_const, nsmul_eq_mul] at hpay
  change (∑ i ∈ H, T.m i) ≤ _
  linarith [T.pack_card hg hd]

theorem cores :
    ∃ r ⊆ T.s, (∀ t ⊆ r, ¬ T.gain t) ∧ (∑ i ∈ T.halo r, T.m i) ≤ 1257*M := by
  obtain ⟨q,hg,hd,hrem⟩ := T.pack_gains
  exact ⟨_,sdiff_subset,hrem,T.halo_mass hg hd⟩

end ThinTrees.LS.Coarse
