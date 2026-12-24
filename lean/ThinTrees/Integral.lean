module

public import ThinTrees.Grid

@[expose] public section
/-!
# Integral points of a binary hull

A corner of the unit cube cannot occur strictly between two distinct points
of the cube. Consequently a convex hull of binary vectors contains no new
integral points. This also covers the empty ground set.
-/

noncomputable section

namespace ThinTrees

private theorem binary_combo_eq_left {a b u v : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
    (h : a * u + b * v = 0 ∨ a * u + b * v = 1) :
    a * u + b * v = u := by
  rcases h with hzero | hone
  · rw [hzero]
    by_contra hne
    have hu' : 0 < u := lt_of_le_of_ne hu.1 hne
    have hpos := add_pos_of_pos_of_nonneg (mul_pos ha hu') (mul_nonneg hb hv.1)
    exact hpos.ne' hzero
  · rw [hone]
    by_contra hne
    have hu' : u < 1 := lt_of_le_of_ne hu.2 (Ne.symm hne)
    have hau := mul_lt_mul_of_pos_left hu' ha
    have hbv := mul_le_mul_of_nonneg_left hv.2 hb
    linarith only [hone, hab, hau, hbv]

/-- Every point on the unit grid in the convex hull of a binary family
already belongs to the family. -/
theorem integral_mem {m : ℕ} {S : Set (EdgeVec m)} (hs : BinarySet S)
    {x : EdgeVec m} (hx : x ∈ convexHull ℝ S) (hg : OnGrid 1 x) : x ∈ S := by
  -- Keep the whole cube except for the corners missing from S.
  let R : Set (EdgeVec m) := {v |
    (∀ e, 0 ≤ v e ∧ v e ≤ 1) ∧ ((∀ e, v e = 0 ∨ v e = 1) → v ∈ S)}
  have hSR : S ⊆ R := by
    intro v hv
    refine ⟨?_, fun _ => hv⟩
    intro e
    rcases hs v hv e with hzero | hone
    · rw [hzero]
      exact ⟨le_rfl, zero_le_one⟩
    · rw [hone]
      exact ⟨zero_le_one, le_rfl⟩
  have hR : Convex ℝ R := by
    apply convex_iff_forall_pos.mpr
    intro v hv w hw a b ha hb hab
    constructor
    · intro e
      change 0 ≤ a * v e + b * w e ∧ a * v e + b * w e ≤ 1
      refine ⟨add_nonneg (mul_nonneg ha.le (hv.1 e).1) (mul_nonneg hb.le (hw.1 e).1), ?_⟩
      have hav := mul_le_mul_of_nonneg_left (hv.1 e).2 ha.le
      have hbw := mul_le_mul_of_nonneg_left (hw.1 e).2 hb.le
      linarith only [hab, hav, hbw]
    · intro hbin
      have heq : a • v + b • w = v := by
        funext e
        exact binary_combo_eq_left ha hb.le hab (hv.1 e) (hw.1 e) (hbin e)
      rw [heq] at hbin ⊢
      exact hv.2 hbin
  have hxR : x ∈ R := convexHull_min hSR hR hx
  apply hxR.2
  intro e
  obtain ⟨a, ha⟩ := hg e
  have hxa : x e = (a : ℝ) := by simpa only [Nat.cast_one, one_mul] using ha
  have ha1 : (a : ℝ) ≤ 1 := by
    rw [← hxa]
    exact (hxR.1 e).2
  have haNat : a ≤ 1 := by exact_mod_cast ha1
  have haBin : a = 0 ∨ a = 1 := by omega
  rcases haBin with h0 | h1
  · left
    simpa only [h0, Nat.cast_zero] using hxa
  · right
    simpa only [h1, Nat.cast_one] using hxa

end ThinTrees
