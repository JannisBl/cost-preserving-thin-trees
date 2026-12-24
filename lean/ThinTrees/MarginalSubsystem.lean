module

public import ThinTrees.MarginalOracle

@[expose] public section

/-! # Infeasibility of the recorded subsystem in the exact-marginal reduction -/

namespace ThinTrees.Marginal
open Finset
variable {m n : ℕ} {G : Graph n m} {C : ℝ} {D : Ellipsoid}
  {x : QVector m} {round : QVector m → Label m} {A : List (Label m)}

/-- Strict separation, rescaled to unit margin on all the recorded trees. -/
theorem unit_margin (S : Finset (Label m))
    (h : real x ∉ convexHull ℝ (incidence '' (↑S : Set (Label m)))) :
    ∃ c : EdgeVec m, ∀ T ∈ S, 1 ≤ cost c (real (normal x T)) := by
  have hf := (finite_toSet S).image incidence
  obtain ⟨l,r,hx,hr⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    (hf.isClosed_convexHull ℝ) h
  let b := r - l (real x)
  let u := fun i : Fin m => (Pi.single i 1 : EdgeVec m)
  let c := fun i => l (u i) / b
  have he (y : EdgeVec m) : cost c y = l y / b := by
    have hl : l y = ∑ i, y i * l (u i) := by
      have hy : ∑ i, y i • u i = y := by
        ext j
        simp [u,Finset.sum_apply,Pi.single_apply,mul_ite]
      conv_lhs => rw [← hy]
      simp [map_sum]
    rw [hl,sum_div]
    exact sum_congr rfl fun i _ => by unfold c; ring
  refine ⟨c,fun T hT => ?_⟩
  have hh := hr (incidence T) (subset_convexHull ℝ _ ⟨T,hT,rfl⟩)
  rw [he,normal_real,map_sub,le_div_iff₀ (show 0 < b from sub_pos.mpr hx),one_mul]
  exact sub_le_sub_right hh.le _

/-- If no zero normal occurs, exactly the same queries can be answered
using only the returned inequalities. A feasible subsystem would contradict
the ellipsoid query bound. -/
theorem Run.infeasible (h : Run D x round (limit D x) A)
    (hn : ¬ ∃ T ∈ A, normal x T = 0) :
    ¬ ∃ c : EdgeVec m, ∀ T ∈ A.toFinset, 1 ≤ cost c (real (normal x T)) := by
  rintro ⟨c,hc⟩
  let B := A.map (normal x)
  have hrows : ∀ a ∈ B.toFinset, Encoded (bits x + 1) a ∧ a ≠ 0 := by
    intro a ha
    obtain ⟨T,hT,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    exact ⟨normal_bits _ _,fun he => hn ⟨T,hT,he⟩⟩
  have hfeas : ∃ c : EdgeVec m, ∀ a ∈ B.toFinset, 1 ≤ cost c (real a) := by
    refine ⟨c,fun a ha => ?_⟩
    obtain ⟨T,hT,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    exact hc T (List.mem_toFinset.mpr hT)
  have hl : B.length < limit D x :=
    D.feasible _ hrows hfeas _ h.history (fun _ ha => List.mem_toFinset.mpr ha)
  rw [show B.length = A.length from List.length_map _,h.stop.resolve_right hn] at hl
  exact lt_irrefl _ hl

/-- In the early-exit case use only the returned integral target. -/
def columns (x : QVector m) (A : List (Label m)) : Finset (Label m) :=
  if ∃ T ∈ A, normal x T = 0 then A.toFinset.filter fun T => normal x T = 0
  else A.toFinset

theorem columns_subset (x : QVector m) (A : List (Label m)) :
    columns x A ⊆ A.toFinset := by
  unfold columns
  split
  · exact filter_subset _ _
  · exact Subset.refl _

theorem Run.size (h : Run D x round (limit D x) A) :
    (columns x A).card ≤ limit D x :=
  (card_le_card (columns_subset _ _)).trans (A.toFinset_card_le.trans h.bound)

theorem Run.hull (h : Run D x round (limit D x) A) :
    real x ∈ convexHull ℝ (incidence '' (↑(columns x A) : Set (Label m))) := by
  by_cases hz : ∃ T ∈ A, normal x T = 0
  · rw [columns,ite_eq_left hz]
    obtain ⟨T,hT,he⟩ := hz
    exact subset_convexHull ℝ _ ⟨T,mem_filter.mpr ⟨List.mem_toFinset.mpr hT,he⟩,normal_zero x T he⟩
  rw [columns,ite_eq_right hz]
  exact by_contra fun hn => h.infeasible hz (unit_margin _ hn)

theorem Run.good (h : Run D x round (limit D x) A) (hr : Rounds G C x round)
    {T : Label m} (ht : T ∈ columns x A) : incidence T ∈ G.good C (real x) := by
  obtain ⟨c,_,rfl⟩ := h.answers _ (List.mem_toFinset.mp (columns_subset _ _ ht))
  exact hr.good c

end ThinTrees.Marginal
