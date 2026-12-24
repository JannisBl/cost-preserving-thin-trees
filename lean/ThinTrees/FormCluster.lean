module

public import ThinTrees.FormOracle

@[expose] public section

/-! # Removed clusters and the laminar family in Section 2.6

We index the doubled tour by directed arcs. A prefix of length t of the
arc p→q belongs to the ball of radius b about u if d(u,p)+t ≤ b.
At radius r we use the closed balls of radius ar/10 for the charges.
The union of these balls with the children they acquire lies inside
the balls of radius ar/5. Storing this outer bound allows for a
description of the remaining tour length by a single prefix per arc.
-/

noncomputable section
namespace ThinTrees.Form.Tour
open Finset
open scoped Classical

variable {V E : Type} {d : V → V → ℝ} {a : ℝ}

structure Metric (d : V → V → ℝ) : Prop where
  nn : ∀ u v, 0 ≤ d u v
  diag : ∀ u, d u u = 0
  symm : ∀ u v, d u v = d v u
  tri : ∀ u v w, d u w ≤ d u v + d v w

structure Walk (d : V → V → ℝ) (E : Type) where
  src : E → V
  dst : E → V
  exits : ∀ s : V → Bool, (∃ v w, s v ≠ s w) → ∃ e, s (src e) = true ∧ s (dst e) = false

structure Cluster (V : Type) where
  r : ℝ
  anchor : V
  points : Finset V

variable {A S : Finset (Cluster V)} {b c : Cluster V} {u v : V}

def radius (a : ℝ) (b : Cluster V) := a * b.r / 10
def mass (a : ℝ) (b : Cluster V) := (b.points.card : ℝ) * radius a b / 2
def diameter (b : Cluster V) := 2002 * b.r

structure Good (d : V → V → ℝ) (a : ℝ) (c : Cluster V) : Prop where
  pos : 0 < c.r
  dense : diameter c ≤ mass a c
  close : ∀ u ∈ c.points, d u c.anchor ≤ 1000 * c.r
  far : ∀ u ∈ c.points, ∃ v, radius a c < d u v
  sep : ∀ u ∈ c.points, ∀ v ∈ c.points, u ≠ v → a * c.r < d u v

structure Family (d : V → V → ℝ) (a : ℝ) (S : Finset (Cluster V)) : Prop where
  metric : Metric d
  pos : 0 < a
  le : a ≤ 1
  good : ∀ b ∈ S, Good d a b
  sep : ∀ b ∈ S, ∀ c ∈ S, b.r = c.r → b ≠ c →
    ∀ u ∈ b.points, ∀ v ∈ c.points, a * b.r < d u v
  gap : ∀ b ∈ S, ∀ c ∈ S, b.r < c.r → 10^7 * b.r ≤ a * c.r

theorem Family.sub (h : Family d a S) (hs : A ⊆ S) : Family d a A where
  metric := h.metric
  pos := h.pos
  le := h.le
  good b hb := h.good b (hs hb)
  sep b hb c hc := h.sep b (hs hb) c (hs hc)
  gap b hb c hc := h.gap b (hs hb) c (hs hc)

/-- A child touches a small ball when one of its enlarged balls may
intersect it. It can then be incorporated in full. -/
def touches (d : V → V → ℝ) (a : ℝ) (c : Cluster V) (u : V) (b : Cluster V) : Prop :=
  ∃ v ∈ b.points, d u v ≤ radius a c + 2 * radius a b

def child (d : V → V → ℝ) (a : ℝ) (c b : Cluster V) : Prop :=
  ∃ u ∈ c.points, touches d a c u b

def next (d : V → V → ℝ) (a : ℝ) (c : Cluster V) (A : Finset (Cluster V)) :=
  insert c (A.filter fun b => ¬ child d a c b)

structure Step (d : V → V → ℝ) (a : ℝ) (c : Cluster V) (A : Finset (Cluster V)) : Prop where
  valid : Family d a (insert c A)
  fresh : c ∉ A
  largest : ∀ b ∈ A, b.r ≤ c.r

namespace Step
variable (h : Step d a c A)
include h

theorem good : Good d a c := h.valid.good c (mem_insert_self _ _)
theorem prior (hb : b ∈ A) : Good d a b := h.valid.good b (mem_insert_of_mem hb)

theorem tiny (hb : b ∈ A) (hu : u ∈ c.points) (ht : touches d a c u b) :
    diameter b ≤ radius a c := by
  have hs : b.r < c.r := by
    apply lt_of_le_of_ne (h.largest b hb)
    intro he
    obtain ⟨v,hv,hv'⟩ := ht
    have hne : c ≠ b := by rintro rfl; exact h.fresh hb
    have hh := h.valid.sep c (mem_insert_self _ _) b (mem_insert_of_mem hb) he.symm hne u hu v hv
    unfold radius at hv'
    rw [he] at hv'
    linarith only [hh,hv',mul_pos h.valid.pos h.good.pos]
  have hh := h.valid.gap b (mem_insert_of_mem hb) c (mem_insert_self _ _) hs
  unfold diameter radius
  linarith only [hh,(h.prior hb).pos]

theorem small (hb : b ∈ A) : 2 * radius a b ≤ b.r := by
  unfold radius
  nlinarith only [mul_le_mul_of_nonneg_right h.valid.le (h.prior hb).pos.le,(h.prior hb).pos]

theorem near (hb : b ∈ A) (_hu : u ∈ c.points) (ht : touches d a c u b) :
    d u b.anchor ≤ radius a c + 1001 * b.r := by
  obtain ⟨v,hv,hd⟩ := ht
  linarith only [hd,h.valid.metric.tri u v b.anchor,(h.prior hb).close v hv,h.small hb]

theorem contains (hb : b ∈ A) (hu : u ∈ c.points) (ht : touches d a c u b)
    (hv : v ∈ b.points) : d u v + 2 * radius a b ≤ 2 * radius a c := by
  have hs := h.tiny hb hu ht
  have hh := h.valid.metric.tri u b.anchor v
  rw [h.valid.metric.symm b.anchor v] at hh
  unfold diameter at hs
  linarith only [hs,hh,h.near hb hu ht,(h.prior hb).close v hv,h.small hb]

theorem unique (hb : b ∈ A) (hu : u ∈ c.points) (ht : touches d a c u b)
    (hv : v ∈ c.points) (ht' : touches d a c v b) : u = v := by
  by_contra hne
  have hh := h.valid.metric.tri u b.anchor v
  rw [h.valid.metric.symm b.anchor v] at hh
  have hs := h.tiny hb hu ht
  have hu' := h.near hb hu ht
  have hv' := h.near hb hv ht'
  unfold diameter radius at *
  linarith only [hs,hu',hv',hh,h.good.sep u hu v hv hne,mul_pos h.valid.pos h.good.pos]

end Step

variable (W : Walk d E)

def edge (W : Walk d E) (e : E) := d (W.src e) (W.dst e)

/-- Prefix lengths charged by the current maximal sets. -/
def lengths (W : Walk d E) (a : ℝ) (A : Finset (Cluster V)) (e : E) : Finset ℝ :=
  insert 0 ((A.sigma Cluster.points).image fun i =>
    min (edge W e) (2 * radius a i.1 - d i.2 (W.src e)))

def paid (W : Walk d E) (a : ℝ) (A : Finset (Cluster V)) (e : E) :=
  (lengths W a A e).max' ⟨0,mem_insert_self _ _⟩

theorem paid_nn (a : ℝ) (A : Finset (Cluster V)) (e : E) : 0 ≤ paid W a A e :=
  le_max' _ _ (mem_insert_self _ _)

theorem paid_le (hd : Metric d) (a : ℝ) (A : Finset (Cluster V)) (e : E) :
    paid W a A e ≤ edge W e := by
  refine max'_le _ _ _ fun r hr => ?_
  rcases mem_insert.mp hr with rfl|hr
  · exact hd.nn _ _
  obtain ⟨i,_,rfl⟩ := mem_image.mp hr
  exact min_le_left _ _

theorem pay (hb : b ∈ A) (hu : u ∈ b.points) {r : ℝ} {e : E}
    (hr : r ≤ edge W e) (hs : d u (W.src e) + r ≤ 2 * radius a b) : r ≤ paid W a A e := by
  have hi : min (edge W e) (2 * radius a b - d u (W.src e)) ∈ lengths W a A e := by
    unfold lengths
    refine mem_insert_of_mem (mem_image.mpr ⟨⟨b,u⟩,mem_sigma.mpr ⟨hb,hu⟩,rfl⟩)
  exact le_trans (le_min hr (by linarith only [hs])) (le_max' _ _ hi)

theorem paid_of_pos {e : E} (hp : 0 < paid W a A e) :
    ∃ b ∈ A, ∃ v ∈ b.points, d v (W.src e) + paid W a A e ≤ 2 * radius a b := by
  have hm : paid W a A e ∈ lengths W a A e := max'_mem _ _
  rcases mem_insert.mp hm with h|h
  · exact False.elim (hp.ne' h)
  obtain ⟨⟨b,v⟩,hb,hv⟩ := mem_image.mp h
  obtain ⟨hb,hu⟩ := mem_sigma.mp hb
  refine ⟨b,hb,v,hu,?_⟩
  rw [← hv]
  exact add_le_of_le_sub_left (min_le_right _ _)

theorem Step.paid_mono (h : Step d a c A) (e : E) :
    paid W a A e ≤ paid W a (next d a c A) e := by
  rcases (paid_nn W a A e).eq_or_lt with h0|h0
  · rw [← h0]; exact paid_nn _ _ _ _
  obtain ⟨b,hb,v,hv,hd⟩ := paid_of_pos W h0
  by_cases ht : child d a c b
  · obtain ⟨u,hu,ht⟩ := ht
    exact pay W (mem_insert_self _ _) hu (paid_le W h.valid.metric a A e)
      (by linarith only [hd,h.contains hb hu ht hv,h.valid.metric.tri u v (W.src e)])
  · exact pay W (mem_insert_of_mem (mem_filter.mpr ⟨hb,ht⟩)) hv
      (paid_le W h.valid.metric a A e) hd

end ThinTrees.Form.Tour
