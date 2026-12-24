module

public import ThinTrees.Schur

@[expose] public section
/-! # Integer separation of entropy constraints in Lemma 3.6

The score of the minimizer is read at the same precision as every
other query. No exact comparison of real logarithms is required. -/

noncomputable section
namespace ThinTrees.Optimization

variable {E : Type*} [Fintype E] [DecidableEq E]

def correction (F : Finset E) : ℤ :=
  2 * F.card * ((Fintype.card E : ℤ) - F.card)

theorem correction_identity (X Y : Finset E) :
    correction X + correction Y - correction (X ∪ Y) - correction (X ∩ Y) =
    4 * ((X \ Y).card : ℤ) * (Y \ X).card := by
  have hu : ((X ∪ Y).card : ℤ) + (X ∩ Y).card = X.card + (Y.card : ℤ) := by
    exact_mod_cast Finset.card_union_add_card_inter X Y
  have hx := Finset.card_sdiff_add_card_inter X Y
  have hy := Finset.card_sdiff_add_card_inter Y X
  rw [Finset.inter_comm] at hy
  have hx' : ((X \ Y).card : ℤ) = X.card - ((X ∩ Y).card : ℤ) := by omega
  have hy' : ((Y \ X).card : ℤ) = Y.card - ((X ∩ Y).card : ℤ) := by omega
  unfold correction
  rw [hx', hy', eq_sub_of_add_eq hu]
  ring

omit [DecidableEq E] in
theorem correction_bounds (X : Finset E) :
    0 ≤ (correction X : ℝ) ∧ (correction X : ℝ) ≤ (Fintype.card E : ℝ)^2 / 2 := by
  have hh : (X.card : ℝ) ≤ Fintype.card E := by exact_mod_cast Finset.card_le_univ X
  unfold correction
  push_cast
  exact ⟨mul_nonneg (by positivity) (sub_nonneg.mpr hh),
    by nlinarith [sq_nonneg ((Fintype.card E : ℝ) - 2 * X.card)]⟩

def rounded (a : Finset E → ℤ) (X : Finset E) := a X + correction X

def WithError (f : Finset E → ℝ) (a : Finset E → ℤ) (h : ℝ) :=
  ∀ X, |h * (a X : ℝ) - f X| ≤ h

theorem rounded_submodular {f : Finset E → ℝ} {a : Finset E → ℤ} {h : ℝ}
    (hh : 0 < h) (ha : WithError f a h)
    (hf : ∀ X Y, f (X ∪ Y) + f (X ∩ Y) ≤ f X + f Y)
    (X Y : Finset E) :
    rounded a (X ∪ Y) + rounded a (X ∩ Y) ≤ rounded a X + rounded a Y := by
  by_cases hx : X ⊆ Y
  · rw [Finset.union_eq_right.mpr hx, Finset.inter_eq_left.mpr hx, add_comm]
  by_cases hy : Y ⊆ X
  · rw [Finset.union_eq_left.mpr hy, Finset.inter_eq_right.mpr hy]
  have hX : 1 ≤ ((X \ Y).card : ℤ) := by
    exact_mod_cast Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr hx)
  have hY : 1 ≤ ((Y \ X).card : ℤ) := by
    exact_mod_cast Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr hy)
  have hc : 4 ≤ correction X + correction Y - correction (X ∪ Y) - correction (X ∩ Y) := by
    rw [correction_identity]
    nlinarith [mul_le_mul_of_nonneg_right hX (show 0 ≤ ((Y \ X).card : ℤ) by omega)]
  have he : a (X ∪ Y) + a (X ∩ Y) ≤ a X + a Y + 4 := by
    have he' : ((a (X ∪ Y) : ℝ) + a (X ∩ Y)) ≤ (a X : ℝ) + a Y + 4 := by
      apply (mul_le_mul_iff_right₀ hh).mp
      linarith only [hf X Y, (abs_le.mp (ha X)).1, (abs_le.mp (ha Y)).1,
        (abs_le.mp (ha (X ∪ Y))).2, (abs_le.mp (ha (X ∩ Y))).2]
    exact_mod_cast he'
  unfold rounded
  omega

theorem integer_entropy {K : Matrix (E × Bool) (E × Bool) ℝ} (hk : K.PosSemidef)
    (z : E → ℝ) (U : Finset E) {a : Finset E → ℤ} {h : ℝ}
    (hh : 0 < h) (ha : WithError (Schur.slack K z U) a h) (X Y : Finset E) :
    rounded a (X ∪ Y) + rounded a (X ∩ Y) ≤ rounded a X + rounded a Y :=
  rounded_submodular hh ha (Schur.slack_submodular hk z U) X Y

omit [DecidableEq E] in
theorem approximate_minimum {f : Finset E → ℝ} {a : Finset E → ℤ} {h : ℝ}
    (hh : 0 < h) (ha : WithError f a h) (X : Finset E)
    (hmin : ∀ Y, rounded a X ≤ rounded a Y) (Y : Finset E) :
    f X ≤ f Y + (2 + (Fintype.card E : ℝ)^2 / 2) * h := by
  have hXY := Int.cast_le (R := ℝ) |>.mpr (hmin Y)
  simp only [rounded, Int.cast_add] at hXY
  have hXY' : (a X : ℝ) ≤ (a Y : ℝ) + (Fintype.card E : ℝ)^2 / 2 := by
    linarith only [hXY, (correction_bounds X).1, (correction_bounds Y).2]
  linarith only [mul_le_mul_of_nonneg_left hXY' hh.le, (abs_le.mp (ha X)).1,
    (abs_le.mp (ha Y)).2]

omit [DecidableEq E] in
theorem separation {f : Finset E → ℝ} {a : Finset E → ℤ} {ω h : ℝ}
    (hh : 0 < h) (hstep : ω = 16 * ((Fintype.card E : ℝ) + 1)^2 * h)
    (ha : WithError f a h) (X : Finset E) (hmin : ∀ Y, rounded a X ≤ rounded a Y) :
    (h * (a X : ℝ) < -2*h → f X < 0) ∧
    (-2*h ≤ h * (a X : ℝ) → ∀ Y, -ω ≤ f Y) := by
  constructor
  · intro hbad
    linarith [(abs_le.mp (ha X)).1]
  · intro hpass Y
    have hc : 5 + (Fintype.card E : ℝ)^2 / 2 ≤ 16 * ((Fintype.card E : ℝ)+1)^2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card E)]
    linarith only [hstep,hpass,(abs_le.mp (ha X)).2, approximate_minimum hh ha X hmin Y,
      mul_le_mul_of_nonneg_right hc hh.le]

/-- The interface used by weak separation. Any fixed integer approximation
rule within the required tolerance can be used at every oracle query. -/
theorem oracle_of_approximation {K : Matrix (E × Bool) (E × Bool) ℝ} (hk : K.PosSemidef)
    (z : E → ℝ) (U : Finset E) {ω h : ℝ} (hh : 0 < h)
    (he : ω = 16 * ((Fintype.card E : ℝ) + 1)^2 * h)
    {a : Finset E → ℤ} (ha : WithError (Schur.slack K z U) a h)
    (minimize : ∀ g : Finset E → ℤ, (∀ X Y, g (X ∪ Y) + g (X ∩ Y) ≤ g X + g Y) →
      ∃ X, ∀ Y, g X ≤ g Y) :
    (∃ F, Schur.slack K z U F < 0) ∨ ∀ F, -ω ≤ Schur.slack K z U F := by
  obtain ⟨X,hX⟩ := minimize (rounded a) (integer_entropy hk z U hh ha)
  have sep := separation hh he ha X hX
  exact (lt_or_ge (h * (a X : ℝ)) (-2*h)).imp (fun hb => ⟨X,sep.1 hb⟩) sep.2

theorem entropy_oracle {K : Matrix (E × Bool) (E × Bool) ℝ} (hk : K.PosSemidef)
    (z : E → ℝ) (U : Finset E) {ω : ℝ} (hω : 0 < ω) :
    (∃ F, Schur.slack K z U F < 0) ∨ ∀ F, -ω ≤ Schur.slack K z U F := by
  let h := ω / (16 * ((Fintype.card E : ℝ) + 1)^2)
  have hh : 0 < h := by unfold h; positivity
  have he : ω = 16 * ((Fintype.card E : ℝ) + 1)^2 * h :=
    (mul_div_cancel₀ ω (by positivity)).symm
  let f := Schur.slack K z U
  refine oracle_of_approximation hk z U hh he (a := fun X => ⌊f X / h⌋) ?_ ?_
  · intro X
    have hl := (le_div_iff₀ hh).mp (Int.floor_le (f X / h))
    have hu := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (f X / h))
    change |h * (⌊f X / h⌋ : ℝ) - f X| ≤ h
    rw [abs_le]
    constructor <;> linarith
  · intro g _
    obtain ⟨Y,_,hp⟩ := Finset.exists_min_image Finset.univ g Finset.univ_nonempty
    exact ⟨Y, fun X => hp X (Finset.mem_univ X)⟩

end ThinTrees.Optimization
