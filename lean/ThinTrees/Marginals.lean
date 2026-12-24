module

public import ThinTrees.Faces
public import ThinTrees.Graphic
public import ThinTrees.Support

@[expose] public section
/-! The cost and exact marginal formulations are equivalent at each fixed
graph, point and thinness constant. Neither rounding theorem is needed here. -/

noncomputable section
namespace ThinTrees

variable {n m : ℕ} {G : Graph n m} {C : ℝ} {x : EdgeVec m}

/-- Express a separating functional as a signed vector of edge costs. -/
private theorem coordinates (l : EdgeVec m →L[ℝ] ℝ) :
    ∃ c : EdgeVec m, ∀ y, cost c y = l y := by
  let unit : Fin m → EdgeVec m := fun i j => if i = j then 1 else 0
  refine ⟨fun i => l (unit i), ?_⟩
  intro y
  have h : (∑ i, y i • unit i) = y := by
    funext j
    simp [Finset.sum_apply, unit, mul_ite]
  calc
    cost (fun i => l (unit i)) y = l (∑ i, y i • unit i) := by
      unfold cost
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, smul_eq_mul, mul_comm]
    _ = l y := congrArg l h

theorem CostRounding.mem_hull (h : CostRounding G C x) :
    x ∈ convexHull ℝ (G.good C x) := by
  have hfin : (G.good C x).Finite := by
    refine ((Set.toFinite G.trees).image incidence).subset ?_
    rintro _ ⟨T, hT, rfl, _, _⟩
    exact ⟨T, hT, rfl⟩
  by_contra hout
  obtain ⟨l, r, hxr, hr⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ _) (hfin.isClosed_convexHull ℝ) hout
  obtain ⟨c, hc⟩ := coordinates l
  obtain ⟨y, hy, hcost⟩ := h c
  rw [hc, hc] at hcost
  exact (hxr.trans (hr y (subset_convexHull ℝ _ hy))).not_ge hcost

theorem cost_of_mem_hull (hx : x ∈ convexHull ℝ (G.good C x)) : CostRounding G C x := by
  intro c
  by_contra h
  have hsub : G.good C x ⊆ (costMap c) ⁻¹' Set.Ioi (cost c x) := by
    intro y hy
    exact lt_of_not_ge (fun hle => h ⟨y, hy, hle⟩)
  have hc := (convex_Ioi (𝕜 := ℝ) (cost c x)).linear_preimage (costMap c)
  exact (lt_irrefl (cost c x)) (convexHull_min hsub hc hx)

theorem incidence_total (T : Finset (Fin m)) : ∑ e, incidence T e = (T.card : ℝ) := by
  unfold incidence
  rw [← Finset.sum_filter, show Finset.univ.filter (fun e => e ∈ T) = T by ext; simp]
  simp

theorem marginals_of_mem_hull (hx : x ∈ convexHull ℝ (G.good C x)) :
    ExactMarginals G C x := by
  have hne : (G.good C x).Nonempty := convexHull_nonempty_iff.mp ⟨x, hx⟩
  obtain ⟨_, T, hT, rfl, _, _⟩ := hne
  refine sparse_marginals _ _ hx (T.card : ℝ) ?_
  rintro _ ⟨U, hU, rfl, _, _⟩
  rw [incidence_total, G.tree_card_eq hU hT]

theorem ExactMarginals.mem_hull (h : ExactMarginals G C x) :
    x ∈ convexHull ℝ (G.good C x) := by
  obtain ⟨s, w, _, hs, hw, hsum, hmean⟩ := h
  have hsub : (↑s : Set (EdgeVec m)) ⊆ G.good C x := fun y hy => hs y hy
  apply convexHull_mono hsub
  rw [Finset.mem_convexHull']
  refine ⟨w, fun y hy => (hw y hy).le, hsum, ?_⟩
  funext e
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hmean e

/-- This equivalence preserves the same constant, including the bound on
the number of distinct trees and strict positivity of all their weights. -/
theorem cost_iff_marginals (G : Graph n m) (C : ℝ) (x : EdgeVec m) :
    CostRounding G C x ↔ ExactMarginals G C x :=
  ⟨fun h => marginals_of_mem_hull h.mem_hull, fun h => cost_of_mem_hull h.mem_hull⟩

end ThinTrees
