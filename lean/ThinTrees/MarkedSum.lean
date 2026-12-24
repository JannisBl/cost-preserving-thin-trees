module

public import ThinTrees.MarkedPairs

@[expose] public section

/-! # Summation over the dyadic scales of a colour -/

noncomputable section
namespace ThinTrees.Marked.Instance

theorem dyadic_gap {r s : ℝ} (hr : ∃ k : ℤ, r = 2^k) (hs : ∃ k : ℤ, s = 2^k)
    (hlt : r < s) : 2*r ≤ s := by
  obtain ⟨i, rfl⟩ := hr
  obtain ⟨j, rfl⟩ := hs
  have hij := (zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp hlt
  rw [mul_comm, ← zpow_add_one₀ (by norm_num : (2:ℝ) ≠ 0)]
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- Distinct dyadic values, summed in decreasing order. -/
theorem dyadic_sum {I : Type} (S : Finset I) (r : I → ℝ) (a : ℝ)
    (ha : 0 ≤ a) (hr : ∀ i ∈ S, ∃ k : ℤ, r i = 2 ^ k)
    (hinj : Set.InjOn r ↑S) (hle : ∀ i ∈ S, r i ≤ a) :
    ∑ i ∈ S, r i ≤ 2*a := by
  classical
  induction S using Finset.strongInductionOn generalizing a with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hn
    · simp; linarith
    obtain ⟨i, hi, hm⟩ := S.exists_max_image r hn
    have htt : ∀ j ∈ S.erase i, r j ≤ a/2 := by
      intro j hj
      obtain ⟨hne, h⟩ := Finset.mem_erase.mp hj
      have hlt := (hm j h).lt_of_ne (fun he => hne (hinj h hi he))
      linarith only [dyadic_gap (hr j h) (hr i hi) hlt, hle i hi]
    have hsub := Finset.erase_subset i S
    have hh := ih _ (Finset.erase_ssubset hi) _ (by positivity)
      (fun j hj => hr j (hsub hj)) (hinj.mono hsub) htt
    linarith only [S.sum_erase_add r hi, hh, hle i hi]

private theorem dyadic_sqrt_sum (S : Finset ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hr : ∀ i ∈ S, ∃ k : ℤ, i = 2^k) (hle : ∀ i ∈ S, i ≤ a) :
    ∑ i ∈ S, Real.sqrt i ≤ 4 * Real.sqrt a := by
  induction S using Finset.strongInductionOn generalizing a with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hn
    · simp
    obtain ⟨i, hi, hm⟩ := S.exists_max_image id hn
    have htt : ∀ j ∈ S.erase i, j ≤ a/2 := by
      intro j hj
      obtain ⟨hne, h⟩ := Finset.mem_erase.mp hj
      have hlt : j < i := lt_of_le_of_ne (hm j h) hne
      linarith only [dyadic_gap (hr j h) (hr i hi) hlt, hle i hi]
    have hh := ih _ (Finset.erase_ssubset hi) _ (by positivity)
      (fun j hj => hr j (Finset.mem_of_mem_erase hj)) htt
    have hs : 4 * Real.sqrt (a/2) ≤ 3 * Real.sqrt a := by
      have hb : 0 ≤ 3 * Real.sqrt a := by positivity
      apply le_of_sq_le_sq _ hb
      rw [mul_pow, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt (by positivity)]
      linarith
    linarith only [S.sum_erase_add Real.sqrt hi, hh, hs, Real.sqrt_le_sqrt (hle i hi)]

def logConstant : ℝ := 8^4 * ((4:ℕ).factorial:ℝ) * Real.exp 1

/-- The factor in (groups) is expressed with the integer base-two logarithm.
A fourth root of n absorbs its fourth power. -/
theorem log_bound (n : ℕ) (hn : 0 < n) :
    (1 + (Nat.log 2 n : ℝ))^4 ≤ logConstant * Real.sqrt (Real.sqrt n) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hpow : (2:ℝ) ^ Nat.log 2 n ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  have hl := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hl
  have hh : (1:ℝ)/2 ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hu : 1 + (Nat.log 2 n : ℝ) ≤ 8 * (1 + Real.log n / 4) := by
    linarith only [hl, mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) (Nat.log 2 n))]
  have he := Real.pow_div_factorial_le_exp (1 + Real.log n / 4)
    (by linarith [Real.log_nonneg hn']) 4
  rw [Real.exp_add, show Real.log (n:ℝ) / 4 = Real.log n / 2 / 2 by ring,
    Real.exp_half, Real.exp_half, Real.exp_log (by positivity)] at he
  refine (pow_le_pow_left₀ (by positivity) hu 4).trans ?_
  rw [mul_pow]
  have hf := (div_le_iff₀ (by positivity : (0:ℝ) < (4:ℕ).factorial)).mp he
  unfold logConstant
  linarith only [hf]

variable {I F V : Type} [Fintype I] [DecidableEq I] [DecidableEq F] {M : Instance I F V}

namespace Groups

variable (G : Groups M) (h : M.Geometry)
include h

/-- Small majority radii account for at most twice the largest mark of this colour. -/
theorem discard (f : F) :
    ∑ i ∈ G.top f, M.r i ≤ (∑ i ∈ G.big f, M.r i) + 2 * M.maximum f := by
  have hsub : G.big f ⊆ G.top f := Finset.filter_subset _ _
  rw [← Finset.sum_sdiff (f := M.r) hsub, add_comm]
  apply add_le_add le_rfl
  refine dyadic_sum _ _ _ (h.maximum_nn f) (fun i _ => h.dyadic i) ?_
    (fun i hi => le_maximum (G.sub f (Finset.mem_sdiff.mp hi).1))
  intro i hi j hj hij
  by_contra hne
  obtain ⟨hti, hni⟩ := Finset.mem_sdiff.mp hi
  obtain ⟨htj, hnj⟩ := Finset.mem_sdiff.mp hj
  have hri : G.R i ≤ 128 * M.r i := le_of_not_gt fun hi' =>
    hni (Finset.mem_filter.mpr ⟨hti, hi'⟩)
  have hrj : G.R j ≤ 128 * M.r j := le_of_not_gt fun hj' =>
    hnj (Finset.mem_filter.mpr ⟨htj, hj'⟩)
  linarith only [hri, hrj, hij, G.close h hti htj, h.separated i j hne hij, h.r_pos i]

omit h in
def charge (f : F) (R : ℝ) : ℝ := R * (1 + (Nat.log 2 (G.group f R).card : ℝ))^4

/-- Equation (groups) for p = 4. The square roots of the different group radii
decrease geometrically. The other square root absorbs the logarithmic loss. -/
theorem group_sum (f : F) :
    ∑ R ∈ G.radii f, G.charge f R ≤ 4 * logConstant * G.budget f := by
  have hb := G.budget_nn h f
  have hl : 0 < logConstant := by unfold logConstant; positivity
  have hmax (R : ℝ) (hr : R ∈ G.radii f) : R ≤ G.budget f := by
    refine le_trans ?_ (G.size_le hr)
    have hc : (1:ℝ) ≤ (G.group f R).card := by exact_mod_cast Finset.card_pos.mpr (G.member hr)
    exact le_mul_of_one_le_left (G.R_info h hr).1.le (Real.one_le_sqrt.mpr hc)
  have hg := dyadic_sqrt_sum _ _ hb (fun R hr => (G.R_info h hr).2) hmax
  calc
    _ ≤ ∑ R ∈ G.radii f, logConstant * Real.sqrt (G.budget f) * Real.sqrt R := by
      refine Finset.sum_le_sum fun R hr => ?_
      have hp := (G.R_info h hr).1
      have hm := G.size_le hr
      have hlog := log_bound _ (Finset.card_pos.mpr (G.member hr))
      calc
        _ ≤ R * (logConstant * Real.sqrt (Real.sqrt (G.group f R).card)) :=
          mul_le_mul_of_nonneg_left hlog hp.le
        _ = logConstant * Real.sqrt (G.size f R) * Real.sqrt R := by
          unfold size
          rw [Real.sqrt_mul (Real.sqrt_nonneg _)]
          linear_combination -(logConstant * Real.sqrt (Real.sqrt (G.group f R).card)) * Real.sq_sqrt hp.le
        _ ≤ _ := by gcongr
    _ = logConstant * Real.sqrt (G.budget f) * (∑ R ∈ G.radii f, Real.sqrt R) := by rw [Finset.mul_sum]
    _ ≤ logConstant * Real.sqrt (G.budget f) * (4 * Real.sqrt (G.budget f)) := by gcongr
    _ = _ := by linear_combination (4 * logConstant) * Real.sq_sqrt hb

end Groups
end ThinTrees.Marked.Instance
