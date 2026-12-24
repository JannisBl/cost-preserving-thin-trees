module

public import ThinTrees.Packing

@[expose] public section

/-!
# Minimal faces and tight inequalities, Section 2.1

In every factor we keep zero coordinates as unused labels until the
terminal restriction to the support. The open-chord certificate below
checks membership in every face, including any constraints not selected
by recursive splitting.
-/

noncomputable section
namespace ThinTrees
open Finset Filter Topology

variable {n m : ℕ} {G : Graph n m} {x : EdgeVec m}

def Graph.inside (G : Graph n m) (W : Finset (Fin n)) :=
  univ.filter fun e ↦ G.src e ∈ W ∧ G.dst e ∈ W

@[simp] theorem Graph.mem_inside {W : Finset (Fin n)} {e : Fin m} :
    e ∈ G.inside W ↔ G.src e ∈ W ∧ G.dst e ∈ W := mem_filter_univ _

/-- The standard spanning tree polytope description recalled in Section 2. -/
def SpanningPolytopeDescription : Prop :=
  ∀ {n m : ℕ} (G : Graph n m), 0 < n → ∀ x : EdgeVec m,
    x ∈ G.poly ↔ (∀ e, 0 ≤ x e) ∧ (∑ e, x e = (n : ℝ) - 1) ∧
      ∀ W : Finset (Fin n), W.Nonempty → ∑ e ∈ G.inside W, x e ≤ (W.card : ℝ) - 1

namespace Decomposition

def Tight (G : Graph n m) (x : EdgeVec m) (W : Finset (Fin n)) : Prop :=
  2 ≤ W.card ∧ W.card < n ∧ ∑ e ∈ G.inside W, x e = (W.card : ℝ) - 1

def prolong (x z : EdgeVec m) (t : ℝ) : EdgeVec m := x + t • (x - z)

/-- Relative-interior certificate in the direction away from z. -/
def Extends (G : Graph n m) (x z : EdgeVec m) : Prop :=
  z ∈ G.poly ∧ ∀ᶠ t in 𝓝 (0:ℝ), prolong x z t ∈ G.poly

lemma Extends.in_face {z : EdgeVec m} (h : Extends G x z) : z ∈ G.face x := by
  refine ⟨h.1, fun F hF hx ↦ ?_⟩
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ prolong x z t ∈ G.poly :=
    (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
      (h.2.filter_mono nhdsWithin_le_nhds)
  obtain ⟨t, ht, hp⟩ := hh.exists
  have he : (t/(1+t)) • z + (1/(1+t)) • prolong x z t = x := by
    ext i
    simp only [prolong, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp
    ring
  exact (hF.ends h.1 hp (by positivity : 0 < t/(1+t)) (by positivity : 0 < 1/(1+t))
    (by field_simp; ring) (he.symm ▸ hx)).1

lemma incident_tree (desc : SpanningPolytopeDescription) (hn : 0 < n)
    {T : Finset (Fin m)} (h : incidence T ∈ G.poly) : T ∈ G.trees := by
  cases n with
  | zero => omega
  | succ n =>
    apply Frame.tree_of_connected G
    · intro s hs
      have hc := G.cut_lower h s hs
      rw [incidence_sum] at hc
      have hp : (T ∩ G.cut s).Nonempty := card_pos.mp (by exact_mod_cast
        (show 0 < ((T ∩ G.cut s).card : ℝ) from by linarith))
      obtain ⟨e, he⟩ := hp
      exact ⟨e, (mem_inter.mp he).1, (mem_filter.mp (mem_inter.mp he).2).2⟩
    · have ht := ((desc G hn _).mp h).2.1
      rw [incidence_sum, inter_univ, Nat.cast_succ, add_sub_cancel_right] at ht
      exact_mod_cast ht

lemma terminal_extends (desc : SpanningPolytopeDescription) (hn : 0 < n)
    (hx : x ∈ G.poly) (hnone : ¬ ∃ W, Tight G x W) {z : EdgeVec m}
    (hz : z ∈ G.poly) (hs : ∀ e, x e = 0 → z e = 0) : Extends G x z := by
  obtain ⟨hxn,hxt,hxw⟩ := (desc G hn _).mp hx
  obtain ⟨hzn,hzt,hzw⟩ := (desc G hn _).mp hz
  have sum_eq (W : Finset (Fin m)) (t : ℝ) :
      ∑ e ∈ W, prolong x z t e = ∑ e ∈ W, x e + t * (∑ e ∈ W, x e - ∑ e ∈ W, z e) := by
    simp only [prolong, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      sum_add_distrib, ← Finset.mul_sum, sum_sub_distrib]
  have ht (t : ℝ) : ∑ e, prolong x z t e = (n:ℝ) - 1 := by
    rw [sum_eq, hxt, hzt]; ring
  have hnn : ∀ᶠ t in 𝓝 (0:ℝ), ∀ e, 0 ≤ prolong x z t e := by
    apply eventually_all.mpr
    intro e
    rcases (hxn e).eq_or_lt with he | he
    · exact Eventually.of_forall fun t ↦ by simp [prolong, ← he, hs e he.symm]
    have hc : ContinuousAt (fun t ↦ prolong x z t e) (0:ℝ) := by
      simp only [prolong, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
      fun_prop
    exact (continuousAt_const.eventually_lt hc (by simpa [prolong] using he)).mono
      fun _ h ↦ h.le
  have hr : ∀ᶠ t in 𝓝 (0:ℝ), ∀ W : Finset (Fin n), W.Nonempty →
      ∑ e ∈ G.inside W, prolong x z t e ≤ (W.card : ℝ) - 1 := by
    apply eventually_all.mpr
    intro W
    by_cases hw : W.Nonempty
    · by_cases hu : W = univ
      · subst W
        have hell : G.inside univ = univ := by ext; simp
        exact Eventually.of_forall fun t _ ↦ by simpa [hell] using (ht t).le
      have hlt : W.card < n := by
        simpa using card_lt_card (ssubset_univ_iff.mpr hu)
      by_cases h1 : W.card = 1
      · have heq (y : EdgeVec m) (hy : y ∈ G.poly) : ∑ e ∈ G.inside W, y e = 0 := by
          apply le_antisymm
          · simpa [h1] using ((desc G hn _).mp hy).2.2 W hw
          exact sum_nonneg fun e _ ↦ G.nonneg hy e
        exact Eventually.of_forall fun t _ ↦ by
          simp [sum_eq, heq _ hx, heq _ hz, h1]
      have h2 : 2 ≤ W.card := by have := card_pos.mpr hw; omega
      have hstrict : ∑ e ∈ G.inside W, x e < (W.card:ℝ) - 1 :=
        (hxw W hw).lt_of_ne fun he ↦ hnone ⟨W, h2, hlt, he⟩
      simp only [sum_eq]
      have hc : ContinuousAt (fun t : ℝ ↦ ∑ e ∈ G.inside W, x e +
          t * (∑ e ∈ G.inside W, x e - ∑ e ∈ G.inside W, z e)) 0 := by fun_prop
      exact (hc.eventually_lt continuousAt_const (by simpa using hstrict)).mono
        fun _ h _ ↦ h.le
    exact Eventually.of_forall fun _ h ↦ (hw h).elim
  exact ⟨hz, (hnn.and hr).mono fun t h ↦ (desc G hn _).mpr ⟨h.1, ht t, h.2⟩⟩

end Decomposition
end ThinTrees
