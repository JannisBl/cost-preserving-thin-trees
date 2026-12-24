module

public import ThinTrees.MarkedClasses

@[expose] public section

/-! # Lemma 2.3, the packing estimate for marked edges -/

noncomputable section
namespace ThinTrees.Marked.Instance

namespace Groups

def packingConstant (C₀ : ℝ) : ℝ :=
  256000 * (Real.sqrt 2 * C₀ * lengthConstant + 1)

theorem packingConstant_nn {C₀ : ℝ} (hC : 0 ≤ C₀) : 0 ≤ packingConstant C₀ := by
  have := lengthConstant_nn
  unfold packingConstant
  positivity

/-- Sum over the actual h values. The two contributions have different
summability arguments, the geometric series and the per-group charge. -/
theorem ball_packing {I F V E : Type} [Fintype I] [Fintype F] [Fintype E]
    [DecidableEq I] [DecidableEq F] {M : Instance I F V} (h : M.Geometry)
    {C₀ : ℝ} (hC : 0 ≤ C₀) (hb : M.BallTests C₀) (A : Copies M E) (G : Groups M) :
    ∑ i ∈ G.keep, M.r i ≤ packingConstant C₀ * (M.D / M.κ + G.charges) := by
  have hex (i : I) : ∃ u n, i ∈ G.keep → G.Window i u n := by
    by_cases hi : i ∈ G.keep
    · obtain ⟨u, n, hh⟩ := G.choose_interval h hi
      exact ⟨u, n, fun _ => hh⟩
    exact ⟨0, 0, fun h' => (hi h').elim⟩
  choose u level hwin using hex
  let J := G.keep.image level
  let Q := Real.sqrt 2 * C₀ * (M.D / M.κ)
  have hD := div_nonneg h.D_nonneg h.κ_pos.le
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hcharge := G.sum_bill h J
  have hnn : 0 ≤ G.charges := (Finset.sum_nonneg
    (fun n _ => mul_nonneg (by positivity) (G.bill_nn h n))).trans hcharge
  calc
    _ = ∑ n ∈ J, ∑ i ∈ G.keep with level i = n, M.r i :=
      (Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem level hi) _).symm
    _ ≤ ∑ n ∈ J, 256000 * (1+(n:ℝ))^3 *
        (Q / Real.sqrt (2^n) + G.bill n) := by
      refine Finset.sum_le_sum fun n _ => level_cost h hC hb A
        (Finset.filter_subset _ _) u ?_
      intro i hi
      obtain ⟨hkeep, heq⟩ := Finset.mem_filter.mp hi
      rw [← heq]
      exact hwin i hkeep
    _ = 256000 * ((∑ n ∈ J, decay n) * Q + ∑ n ∈ J, (1+(n:ℝ))^3 * G.bill n) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by unfold decay; ring
    _ ≤ 256000 * (lengthConstant * Q + G.charges) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_right (sum_decay J) hQ) hcharge) (by norm_num)
    _ ≤ _ := by
      unfold packingConstant Q
      linarith only [hD, mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hC)
        lengthConstant_nn) hnn]

end Groups

/-- Lemma 2.3 in the no-refinement branch. Both split-test hypotheses refer
to the input marked records and the same packing of original copies. The
coefficient matrix is common to all cuts. The constant precedes all data
other than C₀, the absolute constant of the ball test. -/
theorem marked (C₀ : ℝ) (hC : 0 ≤ C₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {I F V E : Type} [Fintype I] [Fintype F] [Fintype E]
      [DecidableEq I] [DecidableEq F] {M : Instance I F V},
      ∀ h : M.Geometry, h.selection.Passes → M.BallTests C₀ → Copies M E →
        ∃ z, M.Certificate z ∧ ∑ i, M.r i ≤ K * (M.W + (M.D + M.form z M.d) / M.κ) := by
  let K := Groups.packingConstant C₀
  have hK : 0 ≤ K := Groups.packingConstant_nn hC
  have hl : 0 < logConstant := by unfold logConstant; positivity
  refine ⟨5 + 2*K + 2*(1+K)*(128*logConstant/3), by positivity, ?_⟩
  intro I F V E _ _ _ _ _ M h ht hb A
  exact marked_of_ball_packing h ht hK (Groups.ball_packing h hC hb A)

end ThinTrees.Marked.Instance
