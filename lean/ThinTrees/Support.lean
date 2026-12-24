module

public import Mathlib

@[expose] public section
/-!
# Sparse distributions with prescribed marginals

All spanning tree incidence vectors have the same coordinate sum. This saves
one point in the usual Carathéodory bound. The argument also covers a graph
with no edges, where a probability distribution still needs one atom.
-/

noncomputable section

open scoped BigOperators

namespace ThinTrees

/-- Translate the common hyperplane to coordinate sum one. Every linear
relation on the translated points then has coefficients summing to zero
and gives an affine relation on the original points. -/
theorem card_le_of_common_sum {m : ℕ} (s : Finset (Fin m → ℝ))
    (hi : AffineIndependent ℝ ((↑) : s → Fin m → ℝ))
    (b : ℝ) (hb : ∀ v ∈ s, ∑ e, v e = b) :
    s.card ≤ max 1 m := by
  classical
  cases m with
  | zero =>
    refine le_trans (Finset.card_le_one.mpr ?_) (le_max_left _ _)
    intro u _ v _
    funext e
    exact Fin.elim0 e
  | succ n =>
    let d : Fin (n + 1) → ℝ := fun e => if e = 0 then 1 - b else 0
    have hd : ∑ e, d e = 1 - b := by simp [d]
    have hsum (v : s) : ∑ e, (v.val + d) e = 1 := by
      simp only [Pi.add_apply, Finset.sum_add_distrib, hb v.val v.property, hd]
      ring
    have hlin : LinearIndependent ℝ (fun v : s => v.val + d) := by
      apply linearIndependent_iff'.2
      intro t c hc
      have hct : ∑ v ∈ t, c v = 0 := by
        have h := congrArg (fun z : Fin (n + 1) → ℝ => ∑ e, z e) hc
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          Finset.sum_const_zero] at h
        rw [Finset.sum_comm] at h
        simpa only [← Finset.mul_sum, hsum, mul_one] using h
      have hvec : ∑ v ∈ t, c v • v.val = 0 := by
        simpa only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hct,
          zero_smul, add_zero] using hc
      exact hi.eq_zero_of_sum_eq_zero hct hvec
    refine le_trans ?_ (le_max_right 1 (n + 1))
    simpa only [Fintype.card_coe, Module.finrank_pi, Fintype.card_fin] using
      hlin.fintype_card_le_finrank

/-- A point in a convex hull on a common sum hyperplane is the mean of
at most `max 1 m` distinct points of the original set, with positive weights. -/
theorem sparse_marginals {m : ℕ} (S : Set (Fin m → ℝ)) (x : Fin m → ℝ)
    (hx : x ∈ convexHull ℝ S) (b : ℝ) (hb : ∀ v ∈ S, ∑ e, v e = b) :
    ∃ (s : Finset (Fin m → ℝ)) (w : (Fin m → ℝ) → ℝ),
      s.card ≤ max 1 m ∧ (∀ v ∈ s, v ∈ S) ∧ (∀ v ∈ s, 0 < w v) ∧
      (∑ v ∈ s, w v) = 1 ∧ (∀ e, ∑ v ∈ s, w v * v e = x e) := by
  classical
  rw [convexHull_eq_union] at hx
  simp only [exists_prop, Set.mem_iUnion] at hx
  obtain ⟨t, ht, hi, hxt⟩ := hx
  have hcard := card_le_of_common_sum t hi b (fun v hv => hb v (ht hv))
  rw [Finset.mem_convexHull'] at hxt
  obtain ⟨w, hw, hw₁, hwx⟩ := hxt
  refine ⟨t.filter (fun v => w v ≠ 0), w, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Finset.card_filter_le _ _).trans hcard
  · exact fun _ hv => ht (Finset.mem_filter.mp hv).1
  · intro v hv
    obtain ⟨hvt, hne⟩ := Finset.mem_filter.mp hv
    exact (hw v hvt).lt_of_ne hne.symm
  · rw [Finset.sum_filter_ne_zero, hw₁]
  · intro e
    rw [Finset.sum_filter_of_ne]
    · simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hwx e
    · intro v _ h hv
      exact h (by rw [hv, zero_mul])

end ThinTrees
