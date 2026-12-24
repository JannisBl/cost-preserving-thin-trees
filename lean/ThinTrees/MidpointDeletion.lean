module

public import ThinTrees.Midpoint
public import ThinTrees.MidpointSlater

@[expose] public section

/-! # Lemma 3.2. Bound the deletion program at a complete assignment -/

noncomputable section
namespace ThinTrees.Midpoint

open SDP
variable {V E G B : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def selected (σ : E → ℝ) (e : E) : ℝ := if σ e = 1 then 1 else 0

namespace Program

variable (P : Program V E G B) (σ : E → ℝ)

/-- Possible deletion costs in the normalized program. -/
def deletionCosts : Set ℝ :=
  {v | ∃ (d : E → ℝ) (α : Alphas V), 0 ≤ d ∧ d ≤ selected σ ∧ 0 ≤ α ∧
    primalSlack P (selected σ) d α ∈ cone V ∧ bill P.p d = v}

omit [DecidableEq E] in
theorem deletion_zero_lower : 0 ∈ lowerBounds (P.deletionCosts σ) := by
  rintro _ ⟨d,_,hd,_,_,_,rfl⟩
  exact Finset.sum_nonneg (fun e _ => mul_nonneg (P.prize_nn e) (hd e))

omit [DecidableEq E] in
theorem deletion_nonempty : (P.deletionCosts σ).Nonempty := by
  refine ⟨_, selected σ, 0, fun e => ?_, le_rfl, le_rfl, ?_, rfl⟩
  · simp [selected]; split <;> norm_num
  · intro x
    have he := P.eps_pos
    have hc := P.coeff_nn
    simp only [primalSlack, sub_self, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
      sub_zero, map_add, map_smul, smul_eq_mul, map_sum, test_pair]
    positivity

/-- First assertion of Lemma 3.2. The infimum of the deletion SDP is bounded by
the value of the convex relaxation. The path bound is just the triangle
inequality iterated along the consecutive path. -/
theorem deletion_le_value [Nonempty V] (hs : ∀ e, σ e = 1 ∨ σ e = -1)
    (hunit : ∑ e, P.p e = 1) (hc : 1 ≤ P.C)
    (hpath : ∀ M : Matrix V V ℝ, Semi M → ∀ i j, M i j ≤ ∑ ij ∈ P.path, M ij.1 ij.2) :
    sInf (P.deletionCosts σ) ≤ P.value σ ∅ := by
  have hw : 0 ≤ selected σ := fun e => by simp [selected]; split <;> norm_num
  have hlo (d : E → ℝ) (α : Alphas V) (hd : 0 ≤ d) (hdw : d ≤ selected σ)
      (ha : 0 ≤ α) (hq : primalSlack P (selected σ) d α ∈ cone V) :
      sInf (P.deletionCosts σ) ≤ bill P.p d :=
    csInf_le ⟨_, P.deletion_zero_lower σ⟩ ⟨d,α,hd,hdw,ha,hq,rfl⟩
  obtain ⟨M,v,hm,hv,hb⟩ := slater P _ hw hc hpath _ hlo
  have hsum : (∑ e, selected σ e * min (P.p e) (P.read M e)) = ∑ e, P.reward M σ e := by
    apply Finset.sum_congr rfl
    intro e _
    simp [selected, reward, ite_mul]
  rw [hsum] at hb
  have hrew : (∑ e, P.reward M σ e) ≤ 1 := by
    rw [← hunit]
    exact Finset.sum_le_sum fun e _ => by
      unfold reward
      split
      · exact min_le_left _ _
      · exact P.prize_nn e
  have h0 := le_csInf (P.deletion_nonempty σ) (P.deletion_zero_lower σ)
  have hdiam := SDP.diameter P hm (hpath M hm) hc (by linarith only [h0, hb, hrew])
  have hd2 : ∀ i j, M i j ≤ 2 := fun i j => (hdiam i j).trans (by norm_num)
  apply le_trans _ (P.dual_le_value M σ hm hd2 hs v hv)
  unfold objective
  unfold charge at hb
  linarith only [hb]

/-- A feasible deletion with any positive additive error. This is the
existence assertion used in halving. A polynomial-time implementation also
requires the bit bounds and the cited SDP algorithm. -/
theorem deletion_approx [Nonempty V] (hs : ∀ e, σ e = 1 ∨ σ e = -1)
    (hunit : ∑ e, P.p e = 1) (hc : 1 ≤ P.C)
    (hpath : ∀ M : Matrix V V ℝ, Semi M → ∀ i j, M i j ≤ ∑ ij ∈ P.path, M ij.1 ij.2)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (d : E → ℝ) (α : Alphas V), 0 ≤ d ∧ d ≤ selected σ ∧ 0 ≤ α ∧
      primalSlack P (selected σ) d α ∈ cone V ∧ bill P.p d ≤ P.value σ ∅ + δ := by
  have h := (P.deletion_le_value σ hs hunit hc hpath).trans_lt (lt_add_of_pos_right _ hδ)
  obtain ⟨_, ⟨d,α,hd,hdw,ha,hq,rfl⟩, ht⟩ := exists_lt_of_csInf_lt (P.deletion_nonempty σ) h
  exact ⟨d,α,hd,hdw,ha,hq,ht.le⟩

end Program
end ThinTrees.Midpoint
