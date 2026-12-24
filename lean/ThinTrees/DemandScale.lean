module

public import ThinTrees.DemandRound
public import ThinTrees.DemandDyadic

@[expose] public section

/-! # Uniform smallness of the rounding loss

The dyadic grouping in `DemandDyadic` removes N from the two
logarithmic factors in favor of k. Then (1+log k)² is at most
101² k^(1/50). The remaining saving in the exponent of t is
7/8 - 1/3 - 13/25 = 13/600.
-/

noncomputable section
namespace ThinTrees.Site.Demand
open Finset Filter

variable {N k t s : ℕ}

lemma log_power (hN : 0 < N) : 1 + Real.log N ≤ 101 * (N:ℝ) ^ (1/100:ℝ) := by
  have h := Real.log_le_rpow_div (Nat.cast_nonneg (α:=ℝ) N) (by norm_num : (0:ℝ) < 1/100)
  have h₁ := Real.one_le_rpow (by exact_mod_cast hN : (1:ℝ) ≤ N) (by norm_num : (0:ℝ) ≤ 1/100)
  linarith

lemma kappa_power (ht : 0 < t) : (kappa t:ℝ) ≤ 2 * (t:ℝ)^(1/3:ℝ) := by
  have h := Real.one_le_rpow (by exact_mod_cast ht : (1:ℝ) ≤ t) (by norm_num : (0:ℝ) ≤ 1/3)
  unfold kappa
  linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (t:ℝ)^(1/3:ℝ))]

lemma loss_bound (ht : 0 < t) (hk : 0 < k) (hk' : k ≤ N) :
    loss t N k ≤ 2611456 * (t:ℝ)^(1/3:ℝ) * (k:ℝ)^(13/25:ℝ) := by
  have hN := hk.trans_le hk'
  have hNp : 0 < (N:ℝ) := by positivity
  have hkp : 0 < (k:ℝ) := by positivity
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hH : H (2*N) ≤ 1 + Real.log (2*(N:ℝ)) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat,H] using harmonic_le_one_add_log (2*N)
  have hH' : H N ≤ 1 + Real.log (2*(N:ℝ)) := (H_mono (by omega : N ≤ 2*N)).trans hH
  have hf : factor t N ≤ (2 * (t:ℝ)^(1/3:ℝ)) / Real.sqrt N := by
    unfold factor
    gcongr
    · exact kappa_power ht
    exact Nat.le_ceil _
  have h₁ := H_pos hN
  have h₂ := H_pos (show 0 < 2*N by omega)
  have h₃ := factor_nonneg t N
  have h₄ := h₂.trans_le hH
  have hlog := Real.log_nonneg hk1
  have hdy := dyadic_uniform hk1 (by exact_mod_cast hN : (1:ℝ) ≤ N)
  rw [min_eq_right (by exact_mod_cast hk' : (k:ℝ) ≤ N)] at hdy
  calc
    _ ≤ 8 * (1 + Real.log (2*(N:ℝ))) * (1 + Real.log (2*(N:ℝ))) *
        ((2 * (t:ℝ)^(1/3:ℝ)) / Real.sqrt N) * k := by unfold loss; gcongr
    _ = 16 * (t:ℝ)^(1/3:ℝ) * ((1+Real.log (2*(N:ℝ)))^2 * k / Real.sqrt N) := by ring
    _ ≤ 16 * (t:ℝ)^(1/3:ℝ) * (16 * Real.sqrt k * (1 + Real.log k)^2) :=
      mul_le_mul_of_nonneg_left hdy (by positivity)
    _ ≤ 16 * (t:ℝ)^(1/3:ℝ) * (16 * Real.sqrt k * (101 * (k:ℝ)^(1/100:ℝ))^2) := by
      gcongr
      exact log_power hk
    _ = _ := by
      rw [Real.sqrt_eq_rpow,show (13/25:ℝ) = 1/2 + (1/100+1/100) by norm_num,
        Real.rpow_add hkp,Real.rpow_add hkp]
      ring

def SmallLoss (t : ℕ) : Prop :=
  ∀ N k s : ℕ, 0 < k → k ≤ N → k ≤ 16*t*s →
    loss t N k ≤ (tau t:ℝ) * s / ⌈(s:ℝ)^(1/4:ℝ)⌉₊

lemma small_loss : ∀ᶠ t : ℕ in atTop, SmallLoss t := by
  have h : ∀ᶠ t : ℕ in atTop, (t:ℝ)^(-(13/600:ℝ)) ≤ 1/83566592 :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<13/600)).comp
      tendsto_natCast_atTop_atTop).eventually (ge_mem_nhds (by norm_num))
  filter_upwards [h,eventually_gt_atTop 0] with t h ht
  intro N k s hk hk' hsize
  have hs : 0 < s := Nat.pos_of_ne_zero fun hs ↦ by simp [hs] at hsize; omega
  have ht' : (0:ℝ) < t := by positivity
  have hs' : (0:ℝ) < s := by positivity
  have hs1 : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hden : (⌈(s:ℝ)^(1/4:ℝ)⌉₊ : ℝ) ≤ 2 * (s:ℝ)^(1/4:ℝ) := by
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ (s:ℝ)^(1/4:ℝ)),
      Real.one_le_rpow hs1 (by norm_num : (0:ℝ) ≤ 1/4)]
  have hb : (k:ℝ)^(13/25:ℝ) ≤ 16 * (t:ℝ)^(13/25:ℝ) * (s:ℝ)^(13/25:ℝ) := by
    refine (Real.rpow_le_rpow (Nat.cast_nonneg k)
      (by exact_mod_cast hsize : (k:ℝ) ≤ 16*t*s) (by norm_num : (0:ℝ) ≤ 13/25)).trans ?_
    rw [Real.mul_rpow (by positivity) hs'.le,Real.mul_rpow (by norm_num) ht'.le]
    have h16 : (16:ℝ)^(13/25:ℝ) ≤ 16 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 16)
        (by norm_num : (13/25:ℝ) ≤ 1)
    gcongr
  have htp : 83566592 * (t:ℝ)^(1/3:ℝ) * (t:ℝ)^(13/25:ℝ) ≤ (tau t:ℝ) := by
    refine le_trans ?_ (Nat.le_ceil ((t:ℝ)^(7/8:ℝ)))
    have he : (t:ℝ)^(-(13/600:ℝ)) * (t:ℝ)^(7/8:ℝ) = (t:ℝ)^(1/3:ℝ) * (t:ℝ)^(13/25:ℝ) := by
      rw [← Real.rpow_add ht',← Real.rpow_add ht']
      norm_num
    linarith only [he,mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (t:ℝ)^(7/8:ℝ))]
  have hsp : (s:ℝ)^(13/25:ℝ) * (s:ℝ)^(1/4:ℝ) ≤ s := by
    rw [← Real.rpow_add hs']
    simpa using Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num : (13/25:ℝ)+1/4 ≤ 1)
  refine (loss_bound ht hk hk').trans ?_
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ 2611456 * (t:ℝ)^(1/3:ℝ) * (16 * (t:ℝ)^(13/25:ℝ) * (s:ℝ)^(13/25:ℝ)) *
        (2 * (s:ℝ)^(1/4:ℝ)) := by gcongr
    _ = (83566592 * (t:ℝ)^(1/3:ℝ) * (t:ℝ)^(13/25:ℝ)) *
        ((s:ℝ)^(13/25:ℝ) * (s:ℝ)^(1/4:ℝ)) := by ring
    _ ≤ _ := mul_le_mul htp hsp (by positivity) (by positivity)

end ThinTrees.Site.Demand
