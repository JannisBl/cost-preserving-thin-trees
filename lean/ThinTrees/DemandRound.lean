module

public import ThinTrees.DemandIntervals
public import ThinTrees.DemandConditional
public import ThinTrees.DemandColor

@[expose] public section

/-! # Deterministic choices for a failed LP

Use the radius representative minimizing the upper bound and select
the first eligible center greedily by conditional expectation. The
cluster color choices in `DemandSplit` use the same principle.
-/

noncomputable section
namespace ThinTrees.Site.Demand
open Finset

variable {n m t N : ℕ} {P : Site n m} {M : Demand P N} {A : Tails P t}
  {D : Finset (Fin (P.rank+1))}

namespace Metric
variable (L : Metric P) (C D : Finset (Fin (P.rank+1))) (r : ℝ) (π : Equiv.Perm (Fin (P.rank+1)))

def newOmissions := Dᶜ.filter (L.omits C r π)
def crossLinks := (live P D).filter (L.cutLink C r π)

def roundCost (t : ℕ) := ((L.crossLinks C D r π).card : ℝ) +
  (t:ℝ) * (L.newOmissions C D r π).card

end Metric

def loss (t N k : ℕ) : ℝ := 8 * H N * H (2*N) * factor t N * k

theorem round {L : Metric P} (hN : 0 < N) (hf : L.Feasible D)
    (hn : L.length D M A = 1) (hl : L.cost D t < factor t N) :
    ∃ (S : Finset (Fin N)) (r : ℝ) (π : Equiv.Perm (Fin (P.rank+1))),
      S.Nonempty ∧ L.roundCost (M.centers A D) D r π t < loss t N S.card ∧
      ∀ i ∈ S, ¬ L.omits (M.centers A D) r π (M.term A D i true) →
        ¬ L.omits (M.centers A D) r π (M.term A D i false) →
        L.cluster (M.centers A D) r π (M.term A D i true) ≠
          L.cluster (M.centers A D) r π (M.term A D i false) := by
  obtain ⟨R,S,hR,hS,hd,hk⟩ := long_demands hN hn
  obtain ⟨r,_,hr,_,hb⟩ := hf.grid_radius hR hN (centers_card (M := M) (A := A) (D := D)) hl
  obtain ⟨π,_,hπ⟩ := L.greedy_order (M.centers A D) D r t
  refine ⟨S,r,π,hS,(hπ.trans_lt hb).trans_le ?_,fun i hi hx hy ↦ ?_⟩
  · rw [div_le_iff₀ hR,loss]
    have hp := H_pos (show 0 < 2*N by omega)
    linarith only [mul_le_mul_of_nonneg_left hk (mul_nonneg hp.le (factor_nonneg t N))]
  exact hf.long_separated π hR hr (term_center i true) hx hy (hd i hi)

end ThinTrees.Site.Demand
