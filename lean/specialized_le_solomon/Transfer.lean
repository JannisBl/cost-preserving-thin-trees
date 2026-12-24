module

public import specialized_le_solomon.Potential
public import specialized_le_solomon.Local

@[expose] public section

/-! Transfer of the potential budget and the two edge estimates to the
connected tiles at one scale. -/
noncomputable section
namespace ThinTrees.LS
open Finset
open scoped Classical

variable {X I J K E : Type} {P : Space X} {M L : ℝ}
  {s : Finset I} {c : I → Set X} {m : I → ℝ} {t : Finset J} {p : J → Finset I}

namespace Split
variable (h : Split s t p)
include h
theorem below {u : Finset J} (hu : u ⊆ t) : u.biUnion p ⊆ s := by
  intro i hi
  obtain ⟨j,hj,hij⟩ := mem_biUnion.mp hi
  exact h.sub _ (hu hj) hij

theorem weight {u : Finset J} (hu : u ⊆ t) (m : I → ℝ) :
    (∑ i ∈ u.biUnion p, m i) = ∑ j ∈ u, ∑ i ∈ p j, m i :=
  sum_biUnion (h.dis.subset (show (u : Set J) ⊆ t from hu))

theorem transfer (hB : Budget P L M s c m) :
    Budget P L M t (fun j => cells (p j) c) (fun j => ∑ i ∈ p j, m i) := by
  intro K u q d sub ne dis bound
  have hd : (u : Set K).PairwiseDisjoint (fun k => (q k).biUnion p) := by
    apply dis_of_unique
    intro a ha b hb i hi hj
    obtain ⟨l,hl,hil⟩ := mem_biUnion.mp hi
    obtain ⟨k,hk,hik⟩ := mem_biUnion.mp hj
    obtain rfl := unique_of_dis h.dis (sub _ ha hl) (sub _ hb hk) hil hik
    exact unique_of_dis dis ha hb hl hk
  have hn : ∀ k ∈ u, ((q k).biUnion p).Nonempty := by
    intro k hk
    obtain ⟨j,hj⟩ := ne k hk
    obtain ⟨i,hi⟩ := h.ne _ (sub k hk hj)
    exact ⟨_,mem_biUnion.mpr ⟨_,hj,hi⟩⟩
  apply le_trans _ (hB K u (fun k => (q k).biUnion p) d
    (fun k hk => h.below (sub k hk)) hn hd (by
      intro k hk
      rw [cells_flat]
      exact bound k hk))
  exact sum_le_sum fun k hk => (congrArg (· - d k) (h.weight (sub k hk) m)).symm.le

end Split

def Band.inside (b : Band P E) (S : Set X) : Finset E :=
  b.edges.filter (fun e => b.a e ∈ S ∧ b.b e ∈ S)

def Band.cost (b : Band P E) (S : Set X) : ℝ :=
  ∑ e ∈ b.inside S, b.w e

theorem Band.positive (b : Band P E) : 0 < b.L := by linarith [b.pos,b.ratio]

/-- Local bounds at the coarse scale. The dense case uses the sparse
oracle. The second case pays only for shortcuts on a connected set. -/
structure Estimates (b : Band P E) (T : Coarse P J b.L M) : Prop where
  dense : ∀ u ⊆ T.s, b.cost (cells u T.c) ≤
    b.χ * (b.L/b.μ) * (∑ i ∈ u, T.m i)
  chain : ∀ u ⊆ T.s, Linked u T.c → (∑ i ∈ u, T.m i) ≤ 387*b.L →
    ∃ d : ℝ, 0 ≤ d ∧ d ≤ (∑ i ∈ u, T.m i) ∧ P.Small (cells u T.c) d ∧
      b.cost (cells u T.c) ≤ 1548 * (b.L/b.μ)^2 * ((∑ i ∈ u, T.m i) - d)

theorem band_dense (b : Band P E) (hm : ∀ i ∈ s, b.μ ≤ m i ∧ m i ≤ 4*b.μ)
    (hd : ∀ i ∈ s, P.Small (c i) (m i)) :
    b.cost (cells s c) ≤ b.χ * (b.L/b.μ) * (∑ i ∈ s, m i) := by
  have hl := b.positive
  have hμ := b.pos
  have hχ : 0 ≤ b.χ := by linarith [b.one]
  have sp := b.sparse I s c
    (fun i hi x hx y hy => P.mono (hd i hi x hx y hy) (hm _ hi).2)
    (b.inside (cells s c)) (filter_subset _ _) (fun _ he => (mem_filter.mp he).2)
  apply sp.trans
  calc
    b.χ * s.card * b.L = b.χ * (b.L/b.μ) * (s.card * b.μ) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Local.mass_card fun i hi => (hm _ hi).1)
      (by positivity)

theorem band_chain (b : Band P E) (hc : Linked s c)
    (hm : ∀ i ∈ s, b.μ ≤ m i ∧ m i ≤ 4*b.μ)
    (hd : ∀ i ∈ s, P.Small (c i) (m i)) (h : (∑ i ∈ s, m i) ≤ 387*b.L) :
    ∃ d : ℝ, 0 ≤ d ∧ d ≤ (∑ i ∈ s, m i) ∧ P.Small (cells s c) d ∧
      b.cost (cells s c) ≤ 1548 * (b.L/b.μ)^2 * ((∑ i ∈ s, m i) - d) := by
  let F := b.inside (cells s c)
  obtain ⟨Δ,hΔ,hmΔ,hdiam,hcnt⟩ := local_bound b s c m hc hm hd F
    (filter_subset _ _) (fun _ he => (mem_filter.mp he).2)
  refine ⟨_,sub_nonneg.mpr hmΔ,sub_le_self _ hΔ,hdiam,?_⟩
  rw [sub_sub_cancel]
  have hL := b.positive
  have hμ := b.pos
  have hnum := hcnt.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)) hΔ)
  calc
    b.cost (cells s c) ≤ ∑ _ ∈ F, 2*b.L :=
      sum_le_sum fun e he => (b.wt _ (mem_filter.mp he).1).2.le
    _ = (F.card * b.μ^2) * (2*b.L / b.μ^2) := by
      rw [sum_const,nsmul_eq_mul]; field_simp
    _ ≤ 2*(387*b.L)*Δ * (2*b.L / b.μ^2) :=
      mul_le_mul_of_nonneg_right hnum (by positivity)
    _ = _ := by ring

theorem at_tiles (b : Band P E) (hs : s.Nonempty) (hc : Linked s c)
    (hn : ∀ i ∈ s, (c i).Nonempty)
    (hm : ∀ i ∈ s, b.μ ≤ m i ∧ m i ≤ 4*b.μ)
    (hd : ∀ i ∈ s, P.Small (c i) (m i))
    (hb : Budget P b.L M s c m) (hnn : 0 ≤ M) :
    ∃ T : Coarse P (Finset I) b.L M, Estimates b T ∧ cells T.s T.c = cells s c := by
  have hL := b.positive
  have hm' : ∀ i ∈ s, 0 ≤ m i ∧ m i ≤ 32*b.L := by
    intro i hi
    obtain ⟨ha,hb'⟩ := hm i hi
    exact ⟨b.pos.le.trans ha,by linarith [b.ratio,b.pos]⟩
  obtain ⟨u,p,hp,hlink,hdiam,hlarge⟩ := balanced (by positivity) hs hc hn hm' hd
  have hsmall (j) (hj : j ∈ u) : P.Small (cells (p j) c) (∑ i ∈ p j, m i) :=
    (hlink _ hj).small (fun i hi => (hm' i (hp.sub _ hj hi)).1)
      (fun i hi => hd i (hp.sub _ hj hi))
  let T : Coarse P (Finset I) b.L M :=
    ⟨u,fun j => cells (p j) c,fun j => ∑ i ∈ p j, m i,hL,hnn,
      hp.inhabited hn,hp.linked hc hn,
      fun j hj => sum_nonneg fun i hi => (hm' i (hp.sub _ hj hi)).1,
      hlarge,fun j hj => by rw [show 128*b.L = 4*(32*b.L) by ring]; exact hdiam j hj,
      hsmall,hp.transfer hb⟩
  refine ⟨T,⟨?_,?_⟩,hp.cover _⟩
  · intro v hv
    have h := band_dense (c := c) (m := m) (s := v.biUnion p) b
      (fun i hi => hm _ (hp.below hv hi)) (fun i hi => hd _ (hp.below hv hi))
    rw [cells_flat,hp.weight hv m] at h
    exact h
  · intro v hv hl hw
    have h := band_chain (c := c) (m := m) (s := v.biUnion p) b
      (Linked.flatten (p := p) (c := c) hl (fun j hj => hlink j (hv hj)))
      (fun i hi => hm _ (hp.below hv hi)) (fun i hi => hd _ (hp.below hv hi))
      (by rw [hp.weight hv]; exact hw)
    rw [cells_flat,hp.weight hv m] at h
    exact h

end ThinTrees.LS
