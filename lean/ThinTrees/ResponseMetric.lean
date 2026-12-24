module

public import ThinTrees.ResponseChoice

@[expose] public section

/-! # Comparing the candidate gains and adding the original Laplacian -/

noncomputable section
namespace ThinTrees.Refined
open Form Matrix Finset

variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  {P : Pool T} {R : Panel P}

abbrev Menu (R : Panel P) := Batch P (asBlocks R) 640000000
abbrev ScaleOK (t : ℕ) := Small t 640000000 markedFactor

structure Safe (R : Panel P) (X : QMat n) : Prop where
  grid : Form.OnGrid (denominator (Fintype.card P.Edge)) (liftMatrix X)
  symm : (liftMatrix X).IsHermitian
  cuts : ∀ s, ground s ⬝ᵥ liftMatrix X *ᵥ ground s ≤ 22 * T.load s
  entries : ∀ i j, |liftMatrix X i j| ≤ cap P
  gain : ScaleOK t → margin n ≤ gainQ R X -
    (∑ e, price (record P) (gamma t) (asBlocks R) e) +
    allowance t * Hstar P (price (record P) (gamma t) (asBlocks R))

def choices (F : Menu R) : List (QMat n) := (List.finRange F.count).map fun j => chosenQ (F.items j)
def winner (F : Menu R) := greatest (gainQ R) 0 (choices F)

theorem winner_spec (F : Menu R) (h : F.Passed) (hQ : Test (asBlocks R)) (he : 0 ≤ eps T) :
    let Y := totalTest (asBlocks R)
    let L := liftMatrix (winner F)
    let w := price (record P) (gamma t) (asBlocks R)
    Candidate P L ∧ 0 ≤ (Y * L).trace ∧
      ∑ e, w e ≤ length T (dist Y (eps T)) / 2 + 20 * gamma t *
        (640000000 * gamma t * Real.log (2 * gamma t) * length T (dist Y (eps T)) / t +
          640000000 * gamma t * (markedFactor *
            (Hstar P w + (length T (dist Y (eps T)) + (Y * L).trace) / (kappa t : ℝ)))) := by
  intro Y L w
  have hw : ∀ e, 0 ≤ w e := price_nn hQ
  have hh := greatest_spec (gainQ R) 0 (choices F)
  have hz : liftMatrix (0 : QMat n) = 0 := by ext; simp [liftMatrix]
  have h0 : 0 ≤ (Y * L).trace := by
    have hn := Rat.cast_le (K := ℝ) |>.mpr hh.2.1
    rw [gain_cast,gain_cast,hz,Matrix.mul_zero,trace_zero] at hn
    exact hn
  have hc (j : Fin F.count) := chosen_spec (F.items j) (h j) hw he
  have hle (j : Fin F.count) : (Y * liftMatrix (chosenQ (F.items j))).trace ≤ (Y * L).trace := by
    have hh' := hh.2.2 (chosenQ (F.items j))
      (List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩)
    have hcast := Rat.cast_le (K := ℝ) |>.mpr hh'
    rw [gain_cast,gain_cast] at hcast
    exact hcast
  refine ⟨?_,h0,F.account.trans ?_⟩
  · unfold L winner
    rcases hh.1 with heq|hx
    · rw [heq,hz]; exact candidate_zero P
    obtain ⟨j,_,heq⟩ := List.mem_map.mp hx
    rw [← heq]
    exact (hc _).1
  have hd : 0 ≤ length T (dist Y (eps T)) := by
    apply length_nn
    intro a b
    exact add_nonneg (dist₀_nn (test_total hQ).1 a b) (by split <;> simp [he])
  have hp := Hstar_nn P hw
  have hk := markedFactor_nn
  gcongr
  calc
    _ ≤ ∑ _i : Fin F.count, markedFactor *
        (Hstar P w + (length T (dist Y (eps T)) + (Y * L).trace) / (kappa t : ℝ)) := by
      refine sum_le_sum fun i _ => (hc i).2.trans ?_
      gcongr
      exact hle i
    _ ≤ _ := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right F.few (by positivity)

def metricQ (F : Menu R) := lapQ T + winner F

theorem metric_safe (F : Menu R) (h : F.Passed) (hQ : Test (asBlocks R)) (hn : 0 < n)
    (ht : 0 < t) : Safe R (metricQ F) := by
  obtain ⟨hy,h1⟩ := test_total hQ
  have he := eps_pos T hn ht
  have h0 : 0 ≤ length T (dist (totalTest (asBlocks R)) (eps T)) := by
    apply length_nn
    intro a b
    exact add_nonneg (dist₀_nn hy a b) (by split <;> simp [he.le])
  obtain ⟨hl,hg,hprice⟩ := winner_spec F h hQ he.le
  have hm : liftMatrix (metricQ F) = T.lap + liftMatrix (winner F) := by
    rw [← lap_cast T]
    ext; simp [metricQ,liftMatrix]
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

end ThinTrees.Refined
