module

public import ThinTrees.OriginalBlock

@[expose] public section

/-! # One common error bound for the two blocks
We may take u = (2300 + K)t^(-1/24) when at most K t^(7/8) trees
are lost before signing. The numerical constants are deliberately loose. -/

noncomputable section
namespace ThinTrees

open Filter Topology
variable {K : ℝ} {t b : ℕ}

theorem rate_limit : Tendsto rate atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : 0 < (1/24 : ℝ))).comp tendsto_natCast_atTop_atTop

theorem rate_bounds (ht : 0 < t) :
    0 ≤ rate t ∧ rate t ≤ 1 ∧ 1 ≤ rate t * t ∧
    (1 : ℝ) / t ≤ rate t ^ 2 ∧ (t : ℝ) ^ (7/8:ℝ) ≤ rate t * t := by
  have h : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  have he : rate t * t = (t:ℝ) ^ (23/24:ℝ) := by
    rw [rate,show (23/24:ℝ) = -(1/24) + 1 by norm_num,Real.rpow_add ht',Real.rpow_one]
  refine ⟨rate_nonneg _,Real.rpow_le_one_of_one_le_of_nonpos h (by norm_num),?_,?_,?_⟩
  · rw [he]; exact Real.one_le_rpow h (by norm_num)
  · rw [one_div,← Real.rpow_neg_one,rate,← Real.rpow_mul_natCast ht'.le]
    exact Real.rpow_le_rpow_of_exponent_le h (by norm_num)
  · rw [he]; exact Real.rpow_le_rpow_of_exponent_le h (by norm_num)

def etaError (t b : ℕ) := Discrepancy.error (3 * rate t ^ 2) (1/(b : ℝ)^2)

theorem signing_parameters (ht : 0 < t) (hb : 1 ≤ b) (hbt : (t:ℝ)/2 ≤ b)
    (hK : 0 ≤ K) (hsmall : (2300+K)*rate t ≤ 1/4) :
    Frame.threshold b ≤ 4 * rate t^2 ∧ 0 ≤ etaError t b ∧ etaError t b ≤ 100 * rate t := by
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  have hb' : 1 ≤ (b:ℝ) := by exact_mod_cast hb
  have hbp : 0 < (b:ℝ) := by linarith
  obtain ⟨hr,_,hrt,hi,_⟩ := rate_bounds ht
  -- The large-packing guard gives b ≥ 2. This saves a factor in each
  -- variance term and leaves the joint error below 100 times the rate.
  have hb2 : (2:ℝ) ≤ b := by
    nlinarith only [hrt, hbt, mul_le_mul_of_nonneg_right hsmall ht'.le,
      mul_nonneg (mul_nonneg hK hr) ht'.le]
  have hb1 : (1:ℝ)/b ≤ 1 := (div_le_one hbp).mpr hb'
  have hib : (1:ℝ)/b ≤ 2 * rate t^2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 2))
    field_simp
    linarith
  have hδ : 1/(b:ℝ)^2 ≤ rate t^2 :=
    le_trans (one_div_le_one_div_of_le ht' (by nlinarith only [hb2,hbt])) hi
  have hq : 1/(b:ℝ)^2 ≤ 1/4 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith only [hb2])
  have hs : Real.sqrt ((3 * rate t ^ 2 + 1/(b:ℝ)^2) * (1 + 1/(b:ℝ)^2)) ≤ 9/4 * rate t := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    have hm := mul_le_mul (show 3 * rate t ^ 2 + 1/(b:ℝ)^2 ≤ 4 * rate t ^ 2 by linarith)
      (show 1 + 1/(b:ℝ)^2 ≤ 5/4 by linarith) (by positivity) (by positivity)
    nlinarith only [hm,sq_nonneg (rate t)]
  have hr1 := (rate_bounds ht).2.1
  unfold Frame.threshold etaError Discrepancy.error
  refine ⟨?_,by positivity,?_⟩
  · calc
      _ ≤ 2 / (b:ℝ) := by gcongr; linarith
      _ ≤ _ := by rw [show (2:ℝ) / b = 2 * (1 / (b:ℝ)) by ring]; linarith only [hib]
  · nlinarith only [hs,hδ,hib,hr,hr1,mul_le_mul_of_nonneg_left hr1 hr]

/-- The packing size from the projected trace inequality. -/
theorem common_size {η : ℝ} (ht : 0 < t) (hK : 0 ≤ K) (hb : 1 ≤ b)
    (hbt : b ≤ t) (hl : (t:ℝ) - K * (t:ℝ)^(7/8:ℝ) ≤ b)
    (he : 0 ≤ η) (he' : η ≤ 100 * rate t) (hu : (2300+K)*rate t ≤ 1/4) :
    ∃ r : ℕ, 0 < r ∧ 2*r ≤ t ∧ (1/2-(2300+K)*rate t) * t ≤ r ∧
      Frame.threshold b * r ≤ 1/2 - η := by
  obtain ⟨hr,_,hrt,_,hp⟩ := rate_bounds ht
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have hbt' : (b:ℝ) ≤ t := by exact_mod_cast hbt
  have heh : 0 ≤ 1/2 - η := by linarith [mul_nonneg hK hr]
  let a := (1/2-η) * b / (1+1/(b:ℝ))
  let r := ⌊a⌋₊
  have hr' : (r:ℝ) ≤ a := Nat.floor_le (by unfold a; positivity)
  have hupper : a ≤ (1/2-η)*b := div_le_self (by positivity) (by simp)
  have hlo : (1/2-η)*b - 1 ≤ a := by
    unfold a
    rw [le_div_iff₀ (by positivity)]
    field_simp
    nlinarith
  have hcount : (1/2-(2300+K)*rate t) * t ≤ r := by
    have heT := mul_le_mul_of_nonneg_right he' ht'.le
    have heB := mul_le_mul_of_nonneg_left hbt' he
    have hkT := mul_le_mul_of_nonneg_left hp hK
    have hfloor : a < (r:ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [hlo,heT,heB,hkT,hl,hfloor,hrt,mul_nonneg hK
      (mul_nonneg hr ht'.le)]
  refine ⟨r, Nat.cast_pos (α := ℝ) |>.mp (lt_of_lt_of_le
    (mul_pos (by linarith) ht') hcount), ?_, hcount, ?_⟩
  · have h : 2 * (r:ℝ) ≤ t := by linarith [mul_nonneg he hb'.le]
    exact_mod_cast h
  · unfold Frame.threshold
    have hd := (le_div_iff₀ (show 0 < 1+1/(b:ℝ) by positivity)).mp hr'
    rw [div_mul_eq_mul_div, div_le_iff₀ hb',mul_comm _ (r:ℝ)]
    exact hd

end ThinTrees
