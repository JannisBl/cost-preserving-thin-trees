module

public import ThinTrees.ExecFaceMax

@[expose] public section

/-! # The menu estimate and safe response for an arbitrary maximizing matrix -/

noncomputable section
namespace ThinTrees.Runtime.Centers
open Form Refined Matrix Finset

variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  {A : Refined T} {R : Refined.Panel A.pool} (F : Menu R)
  (X : Fin F.count → QMat n) (W : QMat n) (h : ∀ j, Passed (F.items j) (X j))
  (hor : W = 0 ∨ ∃ j, X j = W) (hzero : gainQ R 0 ≤ gainQ R W)
  (hmax : ∀ j, gainQ R (X j) ≤ gainQ R W)
  (hQ : Test (asBlocks R))

include h hor hzero hmax hQ

theorem maximum_bound (he : 0 ≤ Form.eps T) :
    let P := A.pool
    let Y := totalTest (asBlocks R)
    let L := liftMatrix W
    let w := price (record P) (gamma t) (asBlocks R)
    Candidate P L ∧ 0 ≤ (Y * L).trace ∧
      ∑ e, w e ≤ length T (dist Y (Form.eps T)) / 2 + 20 * gamma t *
        (640000000 * gamma t * Real.log (2 * gamma t) * length T (dist Y (Form.eps T)) / t +
          640000000 * gamma t * (markedFactor *
            (Hstar P w + (length T (dist Y (Form.eps T)) + (Y * L).trace) / (kappa t : ℝ)))) := by
  intro P Y L w
  have hw : ∀ e, 0 ≤ w e := price_nn hQ
  have hz : liftMatrix (0 : QMat n) = 0 := by ext; simp [liftMatrix]
  have h0 : 0 ≤ (Y * L).trace := by
    have hn := Rat.cast_le (K := ℝ) |>.mpr hzero
    rw [gain_cast,gain_cast,hz,Matrix.mul_zero,trace_zero] at hn
    exact hn
  have hc := h
  have hle (j : Fin F.count) : (Y * liftMatrix (X j)).trace ≤ (Y * L).trace := by
    have hcast := Rat.cast_le (K := ℝ) |>.mpr (hmax j)
    rw [gain_cast,gain_cast] at hcast
    exact hcast
  refine ⟨?_,h0,F.account.trans ?_⟩
  · change Candidate P (liftMatrix W)
    rcases hor with heq|⟨j,heq⟩
    · rw [heq,hz]; exact candidate_zero P
    rw [← heq]
    exact (hc j).1
  have hd : 0 ≤ length T (dist Y (Form.eps T)) := by
    apply length_nn
    intro a b
    exact add_nonneg (dist₀_nn (test_total hQ).1 a b) (by split <;> simp [he])
  have hp := Hstar_nn P hw
  have hk := markedFactor_nn
  gcongr
  calc
    _ ≤ ∑ _i : Fin F.count, markedFactor *
        (Hstar P w + (length T (dist Y (Form.eps T)) + (Y * L).trace) / (kappa t : ℝ)) := by
      refine sum_le_sum fun i _ => (hc i).2.trans ?_
      gcongr
      exact hle i
    _ ≤ _ := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right F.few (by positivity)

theorem max_safe (hn : 0 < n) (ht : 0 < t) : Safe R (lapQ T + W) := by
  let P := A.pool
  obtain ⟨hy,h1⟩ := test_total hQ
  have he := Form.eps_pos T hn ht
  have h0 : 0 ≤ length T (dist (totalTest (asBlocks R)) (Form.eps T)) := by
    apply length_nn
    intro a b
    exact add_nonneg (dist₀_nn hy a b) (by split <;> simp [he.le])
  obtain ⟨hl,hg,hprice⟩ := maximum_bound F X W h hor hzero hmax hQ he.le
  have hm : liftMatrix (lapQ T + W) = T.lap + liftMatrix W := by
    rw [← lap_cast T]
    ext; simp [liftMatrix]
  constructor
  · rw [hm]; exact (lap_grid T _).add hl.grid
  · rw [hm]; exact (T.lap_pos ht).isHermitian.add hl.symm
  · intro s
    rw [hm,add_mulVec,dotProduct_add,T.ground_load]
    linarith only [hl.cuts s]
  · intro i j
    rw [hm,Matrix.add_apply]
    exact (abs_add_le _ _).trans ((add_le_add (lap_entry T i j) (hl.entries i j)).trans
      (le_max_right _ _))
  · intro hs
    have hh := hs.payoff h0 (length_eps_le T hn ht hy h1) hg (Hstar_nn P (price_nn hQ)) hprice
    rw [gain_cast,hm,Matrix.mul_add,trace_add]
    refine le_trans ?_ hh
    rw [margin,div_le_iff₀ (by positivity)]
    linarith only [vertex_energy T ht hy h1]

end ThinTrees.Runtime.Centers
