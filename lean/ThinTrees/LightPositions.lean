module

public import ThinTrees.LightSpanner

@[expose] public section

/-! # Contracting zero links and subdividing positive links

The new graph has vertices 0 through last. The old position a maps to
the sum of the segment counts of links strictly preceding a. Thus a
zero-length link is contracted, even along a run of consecutive ties.
-/

noncomputable section
namespace ThinTrees.Chords.Data
open Finset
open scoped Classical
variable {V E : Type} [Fintype V] {x : Data V E} {ord : Order V} {ξ : ℝ}

structure Road (x : Data V E) (ord : Order V) (ξ : ℝ) where
  start : V
  last : V
  first : ∀ a, (ord start).val ≤ (ord a).val
  final : ∀ a, (ord a).val ≤ (ord last).val
  nonneg : ∀ a b, 0 ≤ x.N a b
  symm : ∀ a b, x.N a b = x.N b a
  clean : x.Clean (consecutive ord)
  scale : x.SmallScale ξ

namespace Road
variable (P : Road x ord ξ) {a b c : V}

def forward (ord : Order V) (a b : V) := (ord a).val + 1 = (ord b).val

instance (a b : V) : Decidable (forward ord a b) := by unfold forward; infer_instance

def link (x : Data V E) (ord : Order V) (a : V) :=
  ∑ b, if forward ord a b then x.N a b else 0

theorem link_eq (x : Data V E) (h : forward ord a b) : link x ord a = x.N a b := by
  unfold link
  rw [sum_eq_single_of_mem b (mem_univ _),ite_eq_left h]
  exact fun c _ hne => ite_eq_right (fun h' =>
    hne (ord.injective (Fin.ext ((Eq.symm h').trans h))))

theorem link_final : link x ord P.last = 0 := by
  refine sum_eq_zero fun b _ => ite_eq_right ?_
  unfold forward
  have := P.final b
  omega

def pref {R : Type} [AddCommMonoid R] (ord : Order V) (f : V → R) (a : V) :=
  ∑ i with (ord i).val < (ord a).val, f i

theorem pref_step {R : Type} [AddCommMonoid R] (f : V → R) (h : forward ord a b) :
    pref ord f b = pref ord f a + f a := by
  have he : (univ.filter fun i => (ord i).val < (ord b).val) =
      insert a (univ.filter fun i => (ord i).val < (ord a).val) := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_insert]
    have heq : (ord i).val = (ord a).val ↔ i = a :=
      ⟨fun h' => ord.injective (Fin.ext h'),by rintro rfl; rfl⟩
    rw [← heq]
    unfold forward at h
    omega
  unfold pref
  rw [he,sum_insert (by simp),add_comm]

theorem pref_start {R : Type} [AddCommMonoid R] (f : V → R) : pref ord f P.start = 0 := by
  exact sum_eq_zero fun i hi => False.elim (((mem_filter.mp hi).2).not_ge (P.first i))

theorem between {p : V → Prop} (ha : p a)
    (step : ∀ i j, forward ord i j → p i → p j) (hab : (ord a).val ≤ (ord b).val) : p b := by
  by_cases hb : p b
  · exact hb
  let S := univ.filter (fun i => (ord a).val ≤ (ord i).val ∧ ¬ p i)
  obtain ⟨z,hz,hm⟩ := exists_min_image S (fun i => (ord i).val)
    ⟨b,mem_filter.mpr ⟨mem_univ _,hab,hb⟩⟩
  obtain ⟨hle,hz'⟩ := (mem_filter.mp hz).2
  have hlt : (ord a).val < (ord z).val := lt_of_le_of_ne hle (fun he =>
    hz' ((ord.injective (Fin.ext he) : a = z) ▸ ha))
  let y := ord.symm ⟨(ord z).val-1,by have := (ord z).isLt; omega⟩
  have he : (ord y).val = (ord z).val-1 := by simp [y]
  have hy : p y := by
    by_contra hn
    have hmem : y ∈ S := mem_filter.mpr ⟨mem_univ _,by omega,hn⟩
    have := hm y hmem
    omega
  exact False.elim (hz' (step y z (by unfold forward; omega) hy))

def count (_P : Road x ord ξ) (a : V) := ⌈link x ord a / (2 * ξ)⌉₊
def slot (P : Road x ord ξ) (a : V) := pref ord P.count a
def stop (P : Road x ord ξ) := P.slot P.last
def unit (P : Road x ord ξ) (a : V) := link x ord a / P.count a

theorem slot_step (h : forward ord a b) : P.slot b = P.slot a + P.count a :=
  pref_step _ h

theorem slot_mono (h : (ord a).val ≤ (ord b).val) : P.slot a ≤ P.slot b := by
  refine sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hi).2 h⟩
  · exact fun _ _ _ => Nat.zero_le _

theorem slot_le (a : V) : P.slot a ≤ P.stop := P.slot_mono (P.final a)

include P in
theorem link_nn (a : V) : 0 ≤ link x ord a := by
  refine sum_nonneg fun b _ => ?_
  split
  · exact P.nonneg _ _
  · exact le_rfl

include P in
theorem link_large (a : V) (h : 0 < link x ord a) : 4 * ξ < link x ord a := by
  by_cases hf : ∃ b, forward ord a b
  · obtain ⟨b,hb⟩ := hf
    rw [link_eq x hb] at h ⊢
    exact P.scale.2.2 _ _ h
  have he : link x ord a = 0 := sum_eq_zero fun b _ => ite_eq_right (fun h' => hf ⟨b,h'⟩)
  exact False.elim (h.ne' he)

theorem cuts (a : V) (h : 0 < P.count a) :
    2 < P.count a ∧ ξ ≤ P.unit a ∧ P.unit a ≤ 2 * ξ ∧ (P.count a : ℝ) * P.unit a = link x ord a := by
  have he : 0 < link x ord a := lt_of_le_of_ne (P.link_nn a) (by
    intro hh
    simp [count,← hh] at h)
  exact subdivision P.scale.1 (P.link_large a he)

theorem count_total (a : V) : (P.count a : ℝ) * P.unit a = link x ord a := by
  rcases (P.link_nn a).eq_or_lt with h|h
  · simp [unit,← h]
  · exact (subdivision P.scale.1 (P.link_large a h)).2.2.2

def contains (P : Road x ord ξ) (i : ℕ) (a : V) := P.slot a ≤ i ∧ i < P.slot a + P.count a

theorem exists_link (i : ℕ) (hi : i < P.stop) : ∃ a, P.contains i a := by
  by_contra he
  have hh : P.slot P.last ≤ i := by
    refine between (ord := ord) (a := P.start) (p := fun a => P.slot a ≤ i)
      (by rw [slot,pref_start]; exact Nat.zero_le _) ?_ (P.first _)
    intro a b hab ha
    rw [P.slot_step hab]
    exact le_of_not_gt (fun hl => he ⟨a,ha,hl⟩)
  exact hi.not_ge hh

theorem slot_strict (h : (ord a).val < (ord b).val) : P.slot a + P.count a ≤ P.slot b := by
  let z := ord.symm ⟨(ord a).val + 1,lt_of_le_of_lt h (ord b).isLt⟩
  have hz : forward ord a z := by simp [forward,z]
  rw [← P.slot_step hz]
  exact P.slot_mono (by unfold forward at hz; omega)

theorem unique {i : ℕ} (ha : P.contains i a) (hb : P.contains i b) : a = b := by
  rcases lt_trichotomy (ord a).val (ord b).val with h|h|h
  · exact False.elim (ha.2.not_ge ((P.slot_strict h).trans hb.1))
  · exact ord.injective (Fin.ext h)
  · exact False.elim (hb.2.not_ge ((P.slot_strict h).trans ha.1))

def segment (P : Road x ord ξ) (i : ℕ) :=
  if h : ∃ a, P.contains i a then P.unit h.choose else 0

theorem seg {i : ℕ} (ha : P.contains i a) : P.segment i = P.unit a := by
  have hh := show ∃ z, P.contains i z from ⟨a,ha⟩
  rw [segment,dite_eq_left hh,P.unique hh.choose_spec ha]

theorem segment_bounds {i : ℕ} (hi : i < P.stop) :
    ξ ≤ P.segment i ∧ P.segment i ≤ 2 * ξ := by
  obtain ⟨a,ha⟩ := P.exists_link i hi
  rw [P.seg ha]
  have hh := P.cuts a (by unfold contains at ha; omega)
  exact ⟨hh.2.1,hh.2.2.1⟩

theorem segment_nn (i : ℕ) : 0 ≤ P.segment i := by
  unfold segment
  split
  · exact div_nonneg (P.link_nn _) (Nat.cast_nonneg _)
  · exact le_rfl

def cost (P : Road x ord ξ) (i : ℕ) := ∑ j ∈ range i, P.segment j

theorem cost_inc (i : ℕ) : P.cost (i+1) = P.cost i + P.segment i := sum_range_succ _ _

theorem cost_mono : Monotone P.cost := monotone_nat_of_le_succ fun i =>
  by rw [P.cost_inc]; exact le_add_of_nonneg_right (P.segment_nn _)

theorem cost_step (h : forward ord a b) : P.cost (P.slot b) = P.cost (P.slot a) + x.N a b := by
  rw [P.slot_step h,cost,sum_range_add]
  congr 1
  rw [sum_congr (g := fun _ => P.unit a) rfl
    (fun j hj => P.seg ⟨by omega,by have := mem_range.mp hj; omega⟩),
    sum_const,card_range,nsmul_eq_mul,P.count_total,link_eq x h]

theorem cost_stop : P.cost P.stop = x.pathWeight ord := by
  have he : P.cost P.stop = pref ord (link x ord) P.last := by
    refine between (ord := ord) (a := P.start) (b := P.last)
      (p := fun a => P.cost (P.slot a) = pref ord (link x ord) a) ?_ ?_ (P.first _)
    · rw [slot,P.pref_start,P.pref_start]; simp [cost]
    · intro a b hab ha
      rw [P.cost_step hab,ha,pref_step _ hab,link_eq x hab]
  rw [he,pref]
  change _ = ∑ a, link x ord a
  apply sum_subset (filter_subset _ _)
  intro i hi hn
  have hh : (ord i).val = (ord P.last).val :=
    le_antisymm (P.final i) (le_of_not_gt fun h => hn (mem_filter.mpr ⟨hi,h⟩))
  rw [ord.injective (Fin.ext hh)]
  exact P.link_final

end Road
end ThinTrees.Chords.Data
