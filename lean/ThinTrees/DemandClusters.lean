module

public import ThinTrees.DemandRadius

@[expose] public section

/-! # Assigning sites to centers and proving the two interval bounds -/

noncomputable section
namespace ThinTrees.Site.Demand.Metric
open Finset

variable {n m t N : ℕ} {P : Site n m} {M : Demand P N} {A : Tails P t}
  {D : Finset (Fin (P.rank+1))} (L : Metric P)
  (C : Finset (Fin (P.rank+1))) (r : ℝ) (π : Equiv.Perm (Fin (P.rank+1)))

def active (i : Fin (P.rank+1)) := (L.siteWindow i).eligible C r

def cluster (i : Fin (P.rank+1)) : Option (Fin (P.rank+1)) :=
  if h : (L.active C r i).Nonempty then some (winner h π).choose else none

def omits (i : Fin (P.rank+1)) : Prop :=
  ∃ c, L.cluster C r π i = some c ∧ r < L.high i c

def cutLink (e : Fin P.ne) : Prop :=
  ¬ L.omits C r π (P.H.src e) ∧ ¬ L.omits C r π (P.H.dst e) ∧
    L.cluster C r π (P.H.src e) ≠ L.cluster C r π (P.H.dst e)

instance (i) : Decidable (L.omits C r π i) := by unfold omits; infer_instance
instance (e) : Decidable (L.cutLink C r π e) := by unfold cutLink; infer_instance

lemma cluster_eq {i c} : L.cluster C r π i = some c ↔ Wins (L.active C r i) π c := by
  unfold cluster
  split
  · rename_i h
    rw [Option.some.injEq]
    exact ⟨fun he ↦ he ▸ (winner h π).choose_spec,fun hw ↦ (winner h π).choose_spec.unique hw⟩
  rename_i h
  exact ⟨by simp,fun hw ↦ (h ⟨c,hw.1⟩).elim⟩

lemma omit_event (i) (h : L.omits C r π i) :
    ∃ c, Wins ((L.siteWindow i).eligible C r) π c ∧
      r ∈ Set.Icc ((L.siteWindow i).lower c) ((L.siteWindow i).upper c) := by
  obtain ⟨c,he,hr⟩ := h
  have hw := (L.cluster_eq C r π).mp he
  exact ⟨c,hw,(mem_filter.mp hw.1).2,hr.le⟩

lemma link_event (e) (h : L.cutLink C r π e) :
    ∃ c, Wins ((L.edgeWindow e).eligible C r) π c ∧
      r ∈ Set.Icc ((L.edgeWindow e).lower c) ((L.edgeWindow e).upper c) := by
  let x := P.H.src e
  let y := P.H.dst e
  let X := L.active C r x
  let Y := L.active C r y
  obtain ⟨hx,hy,hne⟩ := h
  have he : (L.edgeWindow e).eligible C r = X ∪ Y := by
    ext c
    change c ∈ (C.filter fun v ↦ min (L.low x v) (L.low y v) ≤ r) ↔
      c ∈ ((C.filter fun v ↦ L.low x v ≤ r) ∪ (C.filter fun v ↦ L.low y v ≤ r))
    simp only [mem_filter,mem_union,min_le_iff]
    tauto
  have hn : (X ∪ Y).Nonempty := by
    by_contra h
    have hx' : ¬ X.Nonempty := fun h' ↦ h (h'.mono subset_union_left)
    have hy' : ¬ Y.Nonempty := fun h' ↦ h (h'.mono subset_union_right)
    apply hne
    change (if h : X.Nonempty then some (winner h π).choose else none) =
      (if h : Y.Nonempty then some (winner h π).choose else none)
    simp [hx',hy']
  rw [he]
  obtain ⟨c,hc⟩ := winner hn π
  have hcx (ha : c ∈ X) : L.cluster C r π x = some c :=
    (L.cluster_eq C r π).mpr ⟨ha,fun _ hb ↦ hc.2 _ (mem_union_left _ hb)⟩
  have hcy (ha : c ∈ Y) : L.cluster C r π y = some c :=
    (L.cluster_eq C r π).mpr ⟨ha,fun _ hb ↦ hc.2 _ (mem_union_right _ hb)⟩
  refine ⟨c,hc,?_⟩
  change min (L.high x c) (L.high y c) ≤ r ∧ r ≤ max (L.low x c) (L.low y c)
  rcases mem_union.mp hc.1 with hcx'|hcy'
  · have h₁ := hcx hcx'
    have h₂ : L.high x c ≤ r := le_of_not_gt fun h ↦ hx ⟨_,h₁,h⟩
    have h₃ : r ≤ L.low y c := le_of_not_gt fun h ↦ hne
      (h₁.trans (hcy (mem_filter.mpr ⟨(mem_filter.mp hcx').1,h.le⟩)).symm)
    exact ⟨min_le_of_left_le h₂,le_max_of_le_right h₃⟩
  have h₁ := hcy hcy'
  have h₂ : L.high y c ≤ r := le_of_not_gt fun h ↦ hy ⟨_,h₁,h⟩
  have h₃ : r ≤ L.low x c := le_of_not_gt fun h ↦ hne
    ((hcx (mem_filter.mpr ⟨(mem_filter.mp hcy').1,h.le⟩)).trans h₁.symm)
  exact ⟨min_le_of_right_le h₂,le_max_of_le_left h₃⟩

variable {L C r}

lemma Feasible.long_separated {R : ℝ} (h : L.Feasible D) (hR : 0 < R)
    (hr : r ∈ Set.Icc R (2*R)) {i j} (hi : i ∈ C)
    (h₁ : ¬ L.omits C r π i) (h₂ : ¬ L.omits C r π j) (h₃ : 8*R ≤ L.d i j) :
    L.cluster C r π i ≠ L.cluster C r π j := by
  intro he
  have he' : (L.active C r i).Nonempty := by
    refine ⟨i,mem_filter.mpr ⟨hi,?_⟩⟩
    change L.d i i - L.p i/2 ≤ r
    rw [h.diag]
    linarith [h.pnn i,hr.1]
  obtain ⟨c,hc⟩ := winner he' π
  have hci := (L.cluster_eq C r π).mpr hc
  have hcj := he.symm.trans hci
  have hl : L.high i c ≤ r := le_of_not_gt fun h ↦ h₁ ⟨_,hci,h⟩
  have hu : L.high j c ≤ r := le_of_not_gt fun h ↦ h₂ ⟨_,hcj,h⟩
  unfold high at hl hu
  linarith [h.tri i c j,h.symm c i,hr.2,h.pnn i,h.pnn j]

end ThinTrees.Site.Demand.Metric
