module

public import ThinTrees.Signing
public import ThinTrees.Ingredients

@[expose] public section

/-! # Assembling all levels of prize rounding (Theorem 1.4) -/

noncomputable section
namespace ThinTrees

variable {n m : ℕ} {B : Set (Finset (Fin m))} {p d : EdgeVec m} {η : ℝ}

theorem level_bounds {Λ₀ Λ : ℕ} (G : Graph n m) (w : List (Fin n))
    (hp : ∀ i, 0 ≤ p i) (he : 0 < η) (hu : η < 1) {j : ℕ} {y z : EdgeVec m} {I : Finset (Fin m)}
    (hg : OnGrid (2^(j+1)) y)
    (hpr : Λ₀ ≤ Λ → (1 - 2 * eps η j) * cost p y ≤ cost p z)
    (hcut : ∀ s, mass G s z ≤ (1 + 4 * eps η j) * mass G s y + charge η Λ j * changes s w)
    (hpi : Λ₀ ≤ Λ → (1 - 2 * losses η j) * cost p z ≤ cost p (incidence I))
    (hci : ∀ s, mass G s (incidence I) ≤
        Real.exp (4 * losses η j) * (mass G s z + charges η Λ j * changes s w)) :
    (Λ₀ ≤ Λ → (1 - 2 * losses η (j+1)) * cost p y ≤ cost p (incidence I)) ∧
      ∀ s, mass G s (incidence I) ≤
        Real.exp (4 * losses η (j+1)) * (mass G s y + charges η Λ (j+1) * changes s w) := by
  have hl : 0 ≤ losses η j := Finset.sum_nonneg fun i _ => (eps_pos he i).le
  have hln : 0 ≤ 1 - 2 * losses η j := by linarith [loss_bound he j]
  have hypos := grid_nonneg (by positivity) hg
  constructor
  · intro hlam
    have hp0 : 0 ≤ cost p y :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hypos i)
    have he' : 0 ≤ losses η j * eps η j * cost p y :=
      mul_nonneg (mul_nonneg hl (eps_pos he j).le) hp0
    rw [losses, Finset.sum_range_succ, ← losses]
    linarith only [hpi hlam, mul_le_mul_of_nonneg_left (hpr hlam) hln, he']
  · intro s
    have hk := Nat.cast_nonneg (α := ℝ) (changes s w)
    have ha := charges_nonneg he Λ j
    have hb := charge_nonneg he Λ j
    have hy' := mass_nonneg G s hypos
    let Z := mass G s y + charges η Λ (j+1) * (changes s w : ℝ)
    have hn : 0 ≤ Z := add_nonneg hy' (mul_nonneg (charges_nonneg he Λ _) hk)
    calc
      _ ≤ _ := hci s
      _ ≤ Real.exp (4 * losses η j) * ((1 + 4 * eps η j) * Z) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        unfold Z
        rw [show charges η Λ (j+1) = charges η Λ j + charge η Λ j from
          Finset.sum_range_succ _ _]
        linarith only [hcut s,
          mul_nonneg (eps_pos he j).le (mul_nonneg (add_nonneg ha hb) hk)]
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (inflate_step η j) hn

/-- Iterate the legal rounding and deletion steps on the same list.
The charge for a cut depends on the original tour, not the new counts. -/
theorem prize_levels {Λ₀ Λ : ℕ} (hh : HalvingAt Λ Λ₀)
    (G : Graph n m) (w : List (Fin n)) (hw : ∀ v, v ∈ w)
    (hB : B.Nonempty) (hex : HasExchange B)
    (hp : ∀ i, 0 ≤ p i) (he : 0 < η) (hu : η < 1)
    (j : ℕ) (y : EdgeVec m) (hy : RankBounds B y) (hg : OnGrid (2^j) y)
    (hy0 : ∀ i, p i = 0 → y i = 0) :
    ∃ I ∈ independentSets B, (Λ₀ ≤ Λ → (1 - 2 * losses η j) * cost p y ≤ cost p (incidence I)) ∧
      ∀ s, mass G s (incidence I) ≤
        Real.exp (4 * losses η j) * (mass G s y + charges η Λ j * changes s w) := by
  induction j generalizing y with
  | zero =>
    obtain ⟨I, hi, rfl⟩ := independent_of_unit_grid hB hy (by simpa using hg)
    exact ⟨I, hi, by simp [losses], by simp [losses, charges]⟩
  | succ j ih =>
    obtain ⟨z, hz, hzgrid, hz0, hpr, hcut⟩ :=
      prize_step hh G w hw hB hex p hp he hu j y hy hg hy0
    obtain ⟨I, hi, hpi, hci⟩ := ih z hz hzgrid hz0
    exact ⟨I,hi,level_bounds G w hp he hu hg hpr hcut hpi hci⟩

/-- The minimal h such that 2^h ≥ 4m/η, with the bit-size bound of §3.4. -/
theorem initial_scale {k : ℕ} (hk : 0 < k) (he : 0 < η) (hu : η < 1) :
    ∃ j : ℕ, 4 * (k : ℝ) ≤ η * 2^j ∧ η * 2^j < 8 * k := by
  have hex : ∃ i : ℕ, 4 * (k : ℝ) ≤ η * 2^i := by
    obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (4 * (k : ℝ) / η) (by norm_num : (1:ℝ) < 2)
    exact ⟨j, by rw [mul_comm η]; exact (div_lt_iff₀ he).mp hj |>.le⟩
  let j := Nat.find hex
  have hj : 4 * (k : ℝ) ≤ η * 2^j := Nat.find_spec hex
  refine ⟨j,hj,?_⟩
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hjp : j ≠ 0 := by intro h; rw [h, pow_zero] at hj; linarith
  have hm : η * 2^(j-1) < 4 * (k : ℝ) :=
    lt_of_not_ge (Nat.find_min hex (show j-1 < j by omega))
  rw [show η * 2^j = η * 2^(j-1)*2 by rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega)]]
  linarith

def active (p d : EdgeVec m) := Finset.univ.filter fun i => 0 < p i ∧ 0 < d i

def rounded_down (p d : EdgeVec m) (j : ℕ) : EdgeVec m :=
  fun i => if i ∈ active p d then (⌊(2:ℝ)^j * d i⌋₊ : ℝ) / (2:ℝ)^j else 0

theorem initial_grid_at (hB : RankBounds B d) (hp : ∀ i, 0 ≤ p i) (hd : ∀ i, 0 ≤ d i)
    (hP : 0 < cost p d) (hsmall : ∀ i, 0 < d i → p i < cost p d)
    {j : ℕ} (hj : 4 * ((active p d).card:ℝ) ≤ η * 2^j) :
    let y := rounded_down p d j
    RankBounds B y ∧ OnGrid (2^j) y ∧ (∀ i, p i = 0 → y i = 0) ∧ (∀ i, y i ≤ d i) ∧
      (1-η/4) * cost p d ≤ cost p y := by
  let A := active p d
  have inactive (i) (hi : i ∉ A) : p i * d i = 0 := by
    simp [A,active] at hi
    rcases (hp i).eq_or_lt with h | h
    · rw [← h, zero_mul]
    · rw [le_antisymm (hi h) (hd i), mul_zero]
  let K : ℝ := 2 ^ j
  have hk : 0 < K := by unfold K; positivity
  let y := fun i => if i ∈ A then (⌊K * d i⌋₊ : ℝ) / K else 0
  have yle (i) : y i ≤ d i := by
    by_cases hi : i ∈ A
    · simp only [y,ite_eq_left hi]
      rw [div_le_iff₀ hk, mul_comm (d i)]
      exact Nat.floor_le (mul_nonneg hk.le (hd i))
    · simpa [y,hi] using hd i
  change RankBounds B y ∧ OnGrid (2^j) y ∧ (∀ i, p i = 0 → y i = 0) ∧ (∀ i, y i ≤ d i) ∧
      (1-η/4) * cost p d ≤ cost p y
  refine ⟨fun S => (Finset.sum_le_sum fun i _ => yle i).trans (hB S), ?_, ?_, yle, ?_⟩
  · intro i
    by_cases hi : i ∈ A
    · refine ⟨⌊K * d i⌋₊, ?_⟩
      simp only [y,ite_eq_left hi,Nat.cast_pow,Nat.cast_ofNat]
      change K * _ = _
      field_simp
    · exact ⟨0, by simp [y,hi]⟩
  · intro i hi
    have h : i ∉ A := by simp [A,active,hi]
    simp [y,h]
  · have hdiff : cost p d - cost p y ≤ (A.card : ℝ) * (cost p d / K) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      unfold cost
      rw [← Finset.sum_sub_distrib]
      refine le_trans (le_of_eq (Finset.sum_subset (Finset.subset_univ A) ?_).symm) ?_
      · intro i _ hi
        simp [inactive i hi,y,hi]
      · apply Finset.sum_le_sum
        intro i hi
        have hdi := (Finset.mem_filter.mp hi).2.2
        have happrox : d i - y i ≤ 1/K := by
          simp only [y,ite_eq_left hi]
          field_simp
          linarith [Nat.lt_floor_add_one (d i * K)]
        rw [← mul_sub]
        exact (mul_le_mul_of_nonneg_left happrox (hp i)).trans (by
          rw [← mul_div_assoc, mul_one]
          exact div_le_div_of_nonneg_right (hsmall i hdi).le hk.le)
    have hbound : (A.card : ℝ) * (cost p d / K) ≤ η / 4 * cost p d := by
      rw [← mul_div_assoc, div_le_iff₀ hk]
      change 4 * (A.card : ℝ) ≤ η * K at hj
      linarith only [mul_le_mul_of_nonneg_right hj hP.le]
    linarith only [hdiff,hbound]

/-- Round the coordinates down. Inactive coordinates receive count zero.
Only the number of remaining symbols enters the scale. -/
theorem initial_grid (hB : RankBounds B d) (hp : ∀ i, 0 ≤ p i) (hd : ∀ i, 0 ≤ d i)
    (hP : 0 < cost p d) (hsmall : ∀ i, 0 < d i → p i < cost p d)
    (he : 0 < η) (hu : η < 1) :
    ∃ (j : ℕ) (y : EdgeVec m), RankBounds B y ∧ OnGrid (2^j) y ∧
      (∀ i, p i = 0 → y i = 0) ∧ (∀ i, y i ≤ d i) ∧
      (1-η/4) * cost p d ≤ cost p y := by
  let A := active p d
  have inactive (i) (hi : i ∉ A) : p i * d i = 0 := by
    simp [A,active] at hi
    rcases (hp i).eq_or_lt with h | h
    · rw [← h, zero_mul]
    · rw [le_antisymm (hi h) (hd i), mul_zero]
  have hA : 0 < A.card := by
    by_contra! h
    have h0 := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    exact hP.ne' (Finset.sum_eq_zero fun i _ => inactive i (by simp [h0]))
  obtain ⟨j, hj, _⟩ := initial_scale hA he hu
  exact ⟨j,_,initial_grid_at hB hp hd hP hsmall hj⟩

end ThinTrees
