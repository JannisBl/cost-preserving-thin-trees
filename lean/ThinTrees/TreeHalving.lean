module

public import ThinTrees.Packing
public import ThinTrees.Ingredients

@[expose] public section
/-! # Iteration in the proof of Theorem 1.3

In reverse order the error terms decay at least geometrically by
2^(-1/24). We sum them by telescoping a bound on the remaining product.
No denominator of x occurs in the initial size or the recursion. -/

noncomputable section
namespace ThinTrees

variable {n m t r : ℕ} {G : Graph n m} {x : EdgeVec m}

theorem Pack.load_eq (T : Pack G x t) (s : Fin n → Bool) :
    T.load s = ∑ i, mass G s (incidence (T i).val) := by
  simp only [Pack.load, Pack.usage, Nat.cast_sum, cast_mark, mass]
  rw [Finset.sum_comm]

theorem Pack.nonneg (T : Pack G x t) (s : Fin n → Bool) : 0 ≤ T.load s :=
  Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem Pack.single_le (T : Pack G x t) (i : Fin t) (s : Fin n → Bool) :
    mass G s (incidence (T i).val) ≤ T.load s := by
  rw [T.load_eq]
  exact Finset.single_le_sum (fun j _ => mass_nonneg G s
    (G.nonneg (G.tree_mem_poly (T j).property.1))) (Finset.mem_univ i)

def rate (t : ℕ) := (t : ℝ) ^ (-(1/24 : ℝ))
def ratio := (2 : ℝ) ^ (1/24 : ℝ)
def envelope (A : ℝ) (t : ℕ) := Real.exp ((8 * A / (ratio-1)) * (1 - rate t))

theorem ratio_gt : 1 < ratio := Real.one_lt_rpow (by norm_num) (by norm_num)

theorem rate_nonneg (t : ℕ) : 0 ≤ rate t := Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem rate_drop (hr : 0 < r) (hs : 2*r ≤ t) :
    ratio * rate t ≤ rate r := by
  have h := Real.rpow_le_rpow_of_nonpos (show 0 < 2 * (r : ℝ) by positivity)
    (show 2 * (r : ℝ) ≤ t by exact_mod_cast hs) (by norm_num : -(1/24:ℝ) ≤ 0)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity),
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)] at h
  exact (le_inv_mul_iff₀ (show 0 < ratio from zero_lt_one.trans ratio_gt)).mp h

theorem envelope_step {A : ℝ} (hA : 0 ≤ A) (hr : 0 < r) (hs : 2*r ≤ t) :
    envelope A r * (1 + 8 * (A * rate t)) ≤ envelope A t := by
  have hq := sub_pos.mpr ratio_gt
  refine (mul_le_mul_of_nonneg_left (show 1 + 8 * (A * rate t) ≤ Real.exp _ by
    rw [add_comm]; exact Real.add_one_le_exp (8 * (A * rate t))) (Real.exp_pos _).le).trans ?_
  unfold envelope
  rw [← Real.exp_add, Real.exp_le_exp]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left (rate_drop hr hs) hA]

/-- One simultaneous packing and cut guarantee. -/
def Repacking : Prop :=
  ∃ (K : ℕ) (A : ℝ), 1 ≤ K ∧ 0 ≤ A ∧
    ∀ {n m : ℕ} (G : Graph (n+1) m) (x : EdgeVec m), x ∈ G.poly →
    ∀ t, K < t → ∀ T : Pack G x t,
      ∃ (r : ℕ) (U : Pack G x r) (u : ℝ),
        0 < r ∧ 2*r ≤ t ∧ 0 ≤ u ∧ u ≤ 1/4 ∧ u ≤ A * rate t ∧
        (1/2-u) * t ≤ r ∧ ∀ s, U.load s ≤ (1/2+u) * T.load s

theorem average_le (T : Pack G x t) (U : Pack G x r) {u A : ℝ}
    (ht : 0 < t) (hr : 0 < r) (hu : 0 ≤ u) (hu' : u ≤ 1/4)
    (ha : u ≤ A * rate t) (hc : (1/2-u) * t ≤ r)
    (s : Fin n → Bool) (hs : U.load s ≤ (1/2+u) * T.load s) :
    U.load s / r ≤ (1+8*(A*rate t)) * (T.load s / t) := by
  have h : 1/2 + u ≤ (1 + 8 * u) * (1/2 - u) := by
    nlinarith [mul_nonneg hu (sub_nonneg.mpr hu')]
  have hp := T.nonneg s
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  calc
    _ ≤ (1 + 8 * u) * (T.load s / t) := by
      rw [div_le_iff₀ hr', ← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ ht']
      have h₁ := mul_le_mul_of_nonneg_right hs ht'.le
      have h₂ := mul_le_mul_of_nonneg_right h (mul_nonneg hp ht'.le)
      have h₃ := mul_le_mul_of_nonneg_left hc (mul_nonneg
        (show 0 ≤ 1+8*u by positivity) hp)
      linarith only [h₁,h₂,h₃]
    _ ≤ _ := by gcongr

end ThinTrees
