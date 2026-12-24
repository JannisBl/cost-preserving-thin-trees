module

public import ThinTrees.ProgramGrid

@[expose] public section
/-! # Size of the geometric grids and dyadic bins in Lemma 3.6 -/

noncomputable section
namespace ThinTrees.Midpoint.Program
variable {E : Type} {p : E → ℝ} {A ε : ℝ}

def rowLimit (A ε : ℝ) :=
  ⌈1 / (ε^2 / A / 1000)⌉₊ * Nat.clog 2 ⌈2*A⌉₊

theorem rowLimit_spec (hA : 0 < A) (he : 0 < ε) :
    2*A ≤ (1 + ε^2/A/1000) ^ rowLimit A ε := by
  let δ := ε^2/A/1000
  have hd : 0 < δ := by unfold δ; positivity
  let k := ⌈1/δ⌉₊
  let j := Nat.clog 2 ⌈2*A⌉₊
  have ht : 1 ≤ (k:ℝ) * δ := (div_le_iff₀ hd).mp (Nat.le_ceil _)
  have hk : 2 ≤ (1+δ)^k := by
    linarith only [ht,one_add_mul_le_pow (by linarith : -2 ≤ δ) k]
  have hj : ⌈2*A⌉₊ ≤ 2^j := Nat.le_pow_clog (by decide) _
  change 2*A ≤ (1+δ)^(k*j)
  rw [pow_mul]
  exact (Nat.le_ceil _).trans ((Nat.cast_le (α := ℝ) |>.mpr hj).trans (by
    push_cast; exact pow_le_pow_left₀ (by norm_num) hk _))

theorem grid_size [Fintype E] (hp : ∀ e, 0 < p e) (hA : 0 < A) (he : 0 < ε) :
    (gridSet p A ε).ncard ≤ Fintype.card E * (rowLimit A ε + 1) := by
  have hsub : gridSet p A ε ⊆ (Set.univ : Set E) ×ˢ Set.Iic (rowLimit A ε) := by
    rintro ⟨e,j⟩ hj
    refine ⟨Set.mem_univ _,?_⟩
    change j ≤ rowLimit A ε
    rcases (show inGrid (p e) A ε j from hj) with rfl|h
    · omega
    by_contra! hl
    have hd : 1 ≤ 1 + ε^2/A/1000 := le_add_of_nonneg_right (by positivity)
    have hr := (rowLimit_spec hA he).trans (pow_le_pow_right₀ hd
      (show rowLimit A ε ≤ j-1 by omega))
    apply h.not_ge
    unfold geometric
    exact (show 2 * p e = p e / A * (2*A) by field_simp).le.trans
      (mul_le_mul_of_nonneg_left hr (div_nonneg (hp e).le hA.le))
  simpa [Set.ncard_prod, Set.ncard_univ,Nat.card_eq_fintype_card] using Set.ncard_le_ncard hsub

theorem bin_size (hA : 0 < A) {L D : ℕ} (hp : ∀ e, 1 ≤ p e * 2^L)
    (hd : 4*A ≤ 2^D) : (binSet p A).ncard ≤ L + D + 2 := by
  let J := Finset.Icc (-((L:ℤ)+D)) 1
  have hsub : binSet p A ⊆ (fun i : ℤ => (2:ℝ)^i) '' (J : Set ℤ) := by
    rintro _ ⟨hl,⟨k,rfl⟩,e,w,hw,hw',hw₁,hw₂⟩
    refine ⟨k,Finset.mem_Icc.mpr ⟨?_,?_⟩,rfl⟩
    · apply (zpow_le_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
      rw [zpow_neg,zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_natCast,zpow_natCast,
        inv_le_iff_one_le_mul₀ (by positivity)]
      have hh := (div_le_iff₀ (by positivity : 0 < 2*A)).mp hw₁
      have hp' : p e ≤ (2:ℝ)^D * 2^k := by nlinarith
      linarith only [hp e,mul_le_mul_of_nonneg_right hp' (by positivity : 0 ≤ (2:ℝ)^L)]
    · exact (zpow_le_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
        (by rw [zpow_one]; exact hw.trans hw₂)
  refine (Set.ncard_le_ncard hsub).trans ((Set.ncard_image_le (f := fun i : ℤ => (2:ℝ)^i) (Finset.finite_toSet J)).trans ?_)
  rw [Set.ncard_coe_finset]
  unfold J
  rw [Int.card_Icc]
  omega

theorem denominator_prize {q : ℚ} {L : ℕ} (hq : 0 < q) (hd : q.den ≤ 2^L) :
    1 ≤ (q:ℝ) * 2^L := by
  have hn : 1 ≤ (q.num:ℚ) := by exact_mod_cast (show 1 ≤ q.num by
    have := Rat.num_pos.mpr hq
    omega)
  have he := Rat.num_div_den q
  have h : 0 < (q.den:ℚ) := by exact_mod_cast q.den_pos
  have hq' : 1 ≤ q * (2:ℚ)^L := by
    exact hn.trans (((div_eq_iff h.ne').mp he).le.trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hd) hq.le))
  exact_mod_cast hq'

end ThinTrees.Midpoint.Program
