module

public import ThinTrees.Marginals

@[expose] public section

/-! # Rational basic solutions for Corollary 1.2

Carathéodory's independent columns give a basic feasible solution to the
marginal equations. On this support normalization and the marginal equations
uniquely determine the coefficients. A rational linear projection fixing 1
therefore fixes each coefficient, since it fixes the right hand side and
all the matrix entries are zero or one. This proves rationality without
making any claim about the running time of finding the support. -/

noncomputable section
namespace ThinTrees

variable {n m : ℕ} {G : Graph n m} {C : ℝ} {x : EdgeVec m}

def RationalPoint (x : EdgeVec m) : Prop :=
  ∀ e, ∃ q : ℚ, (q : ℝ) = x e

def RationalMarginals (G : Graph n m) (C : ℝ) (x : EdgeVec m) : Prop :=
  ∃ (s : Finset (EdgeVec m)) (w : EdgeVec m → ℚ),
    s.card ≤ max 1 m ∧ (∀ y ∈ s, y ∈ G.good C x) ∧
    (∀ y ∈ s, 0 < w y) ∧ (∑ y ∈ s, w y) = 1 ∧
    (∀ e, ∑ y ∈ s, (w y : ℝ) * y e = x e)

theorem basic_solution_rational (t : Finset (EdgeVec m))
    (hi : AffineIndependent ℝ ((↑) : t → EdgeVec m))
    (ht : ∀ y ∈ t, ∀ e, y e = 0 ∨ y e = 1)
    (w : EdgeVec m → ℝ) (hsum : ∑ y ∈ t, w y = 1)
    (hmean : ∑ y ∈ t, w y • y = x) (hx : RationalPoint x) :
    ∃ v : EdgeVec m → ℚ, ∀ y ∈ t, (v y : ℝ) = w y := by
  obtain ⟨π, hπ⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : ℝ) ≠ 0)
  have fixed (e : Fin m) : (π (x e) : ℝ) = x e := by
    obtain ⟨q, hq⟩ := hx e
    have h : π (q : ℝ) = q := by
      simpa [Rat.smul_def, hπ] using π.map_smul q (1 : ℝ)
    rw [← hq, h]
  refine ⟨fun y => π (w y), hi.eq_of_sum_eq_sum_subtype ?_ ?_⟩
  · rw [← Rat.cast_sum, ← map_sum, hsum, hπ, Rat.cast_one]
  · rw [hmean]
    funext e
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have he := congrFun hmean e
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at he
    calc
      _ = ∑ y ∈ t, (π (w y * y e) : ℝ) := by
        refine Finset.sum_congr rfl fun y hy => ?_
        rcases ht y hy e with h | h <;> simp [h]
      _ = x e := by rw [← Rat.cast_sum, ← map_sum, he, fixed]

/-- The rational coefficient conclusion at the same constant as the
cost guarantee. Deleting the zero basic variables gives strict positivity. -/
theorem CostRounding.rational_marginals (hc : CostRounding G C x)
    (hx : RationalPoint x) : RationalMarginals G C x := by
  classical
  have h := hc.mem_hull
  obtain ⟨_, T, hT, rfl, _, _⟩ := convexHull_nonempty_iff.mp ⟨x, h⟩
  rw [convexHull_eq_union] at h
  simp only [exists_prop, Set.mem_iUnion] at h
  obtain ⟨t, ht, hi, hxt⟩ := h
  have hcard := card_le_of_common_sum t hi T.card (by
    intro y hy
    obtain ⟨U, hU, rfl, _, _⟩ := ht hy
    rw [incidence_total, G.tree_card_eq hU hT])
  obtain ⟨w, hw, hw1, hwx⟩ := Finset.mem_convexHull'.mp hxt
  obtain ⟨v, hv⟩ := basic_solution_rational t hi (by
    intro y hy e
    obtain ⟨U, _, rfl, _, _⟩ := ht hy
    by_cases he : e ∈ U <;> simp [incidence, he]) w hw1 hwx hx
  refine ⟨t.filter (fun y => v y ≠ 0), v, (Finset.card_filter_le _ _).trans hcard,
    fun _ hy => ht (Finset.mem_filter.mp hy).1, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨hyt, hne⟩ := Finset.mem_filter.mp hy
    have hpos : 0 ≤ (v y : ℝ) := (hv y hyt).symm ▸ hw y hyt
    exact lt_of_le_of_ne (by exact_mod_cast hpos) (Ne.symm hne)
  · rw [Finset.sum_filter_ne_zero]
    apply Rat.cast_injective (α := ℝ)
    rw [Rat.cast_sum, Rat.cast_one, ← hw1]
    exact Finset.sum_congr rfl hv
  · intro e
    rw [Finset.sum_filter_of_ne]
    · have he := congrFun hwx e
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at he
      exact (Finset.sum_congr rfl fun y hy => by rw [hv y hy]).trans he
    · intro y _ hne hzero
      exact hne (by simp [hzero])

end ThinTrees
