module

public import ThinTrees.PrizeSteps
public import ThinTrees.Prize

@[expose] public section

/-! # Initial grid, exceptional cases and one trial at a given Λ -/

namespace ThinTrees.PrizeAlgorithm
open Finset Marginal MoveSearch

variable {m n Λ₀ Λ : ℕ} {B : Set (Label m)} {oracle : Label m → Bool}
  {η : ℚ} {Cf : ℝ} {G : Graph n m} {w : List (Fin n)} {x p d : QVector m}

def value (p d : QVector m) := ∑ i, p i * d i

def live (p d : QVector m) := univ.filter fun i => 0 < p i ∧ 0 < d i

def large (p d : QVector m) := univ.filter fun i => 0 < d i ∧ value p d ≤ p i

def height (η : ℚ) (k : ℕ) := Nat.clog 2 ⌈(4 * k : ℚ) / η⌉₊

def start (p d : QVector m) (j : ℕ) : State m := fun i =>
  if i ∈ live p d then ⌊(2:ℚ)^j * d i⌋₊ else 0

lemma value_cast (p d : QVector m) : (value p d : ℝ) = cost (real p) (real d) := by
  simp [value,cost,real]

lemma live_eq (p d : QVector m) : live p d = active (real p) (real d) := by
  ext i
  simp [live,active,real]

lemma height_le (he : (0:ℝ) < η) (k : ℕ) :
    4 * (k:ℝ) ≤ η * 2^(height η k) := by
  have he' : 0 < η := by exact_mod_cast he
  have h := (Nat.ceil_le.mp (Nat.le_pow_clog (by decide : 1 < 2) ⌈(4*k:ℚ)/η⌉₊))
  have hh := (div_le_iff₀ he').mp h
  rw [mul_comm (η:ℝ)]
  unfold height
  exact_mod_cast hh

lemma height_lt (he : (0:ℝ) < η) (hu : (η:ℝ) < 1) {k : ℕ} (hk : 0 < k) :
    η * (2:ℝ)^(height η k) < 8*k := by
  let j := height η k
  have hp : 0 < j := by
    by_contra! hh
    have h := height_le he k
    rw [show height η k = 0 from Nat.eq_zero_of_le_zero hh,pow_zero] at h
    linarith [show 1 ≤ (k:ℝ) by exact_mod_cast hk]
  have hlt : 2^(j-1) < ⌈(4*k:ℚ)/η⌉₊ :=
    Nat.pow_lt_of_lt_clog (show j-1 < j by omega)
  have h' := (lt_div_iff₀ (show 0 < η by exact_mod_cast he)).mp (Nat.lt_ceil.mp hlt)
  have h : (2:ℝ)^(j-1) * η < 4*k := by exact_mod_cast h'
  rw [show height η k = (j-1)+1 from (Nat.sub_add_cancel hp).symm,pow_succ]
  linarith

lemma height_mono (he : (0:ℝ) < η) (p d : QVector m) :
    height η (live p d).card ≤ height η m := by
  have he' : 0 < η := by exact_mod_cast he
  have hc : (live p d).card ≤ m := by simpa using card_le_univ (live p d)
  unfold height
  gcongr

lemma start_values (hd : ∀ i, 0 ≤ real d i) (p : QVector m) (j : ℕ) :
    values j (start p d j) = rounded_down (real p) (real d) j := by
  ext i
  by_cases h : i ∈ active (real p) (real d)
  · have hq : 0 ≤ (2:ℚ)^j * d i := by
      have hd' : 0 ≤ d i := by exact_mod_cast (show (0:ℝ) ≤ d i from hd i)
      positivity
    have hcast (q : ℚ) (hq : 0 ≤ q) : ⌊(q:ℝ)⌋₊ = ⌊q⌋₊ := by
      rw [Nat.floor_eq_iff (by exact_mod_cast hq : (0:ℝ) ≤ q)]
      exact_mod_cast (Nat.floor_eq_iff hq).mp (rfl : ⌊q⌋₊ = ⌊q⌋₊)
    have hf : ⌊(2:ℝ)^j * real d i⌋₊ = ⌊(2:ℚ)^j * d i⌋₊ := by
      simpa [real] using hcast _ hq
    simp [values,start,live_eq,rounded_down,h,hf]
  simp [values,start,live_eq,rounded_down,h]

lemma small (hx : ∀ s, NontrivialCut s → 1 ≤ mass G s (real x)) (hf : 0 < Cf) (he : (0:ℝ) < η) (hu : (η:ℝ) < 1)
    (Λ : ℕ) (I : Label m) (hi : I.card ≤ 1) :
    G.Thin (prizeConstant Cf Λ / (η:ℝ)^20) (real x) I := by
  have hC : 1 ≤ prizeConstant Cf Λ / (η:ℝ)^20 := by
    rw [le_div_iff₀ (by positivity),one_mul]
    exact (pow_le_one₀ he.le hu.le).trans (prizeConstant_one hf Λ)
  intro s hs
  rw [incidence_sum]
  have ha : ((I ∩ G.cut s).card : ℝ) ≤ 1 := by
    exact_mod_cast (card_le_card inter_subset_left).trans hi
  exact ha.trans (one_le_mul_of_one_le_of_one_le hC (hx s hs))

namespace Half
variable (A : Half m Λ₀)

def trial (G : Graph n m) (w : List (Fin n)) (p d : QVector m) (η : ℚ) (Λ : ℕ) :
    IndependencePlan m (Label m) :=
  if value p d = 0 then .done ∅
  else if h : (large p d).Nonempty then .done {(large p d).min' h}
  else
    let j := height η (live p d).card
    A.levels G w p η Λ j (start p d j)

def trialBudget (η : ℚ) := ∑ i ∈ range (height η m), A.budget i

theorem trial_spec (hw : ∀ v, v ∈ w)
    (hc : ∀ s, NontrivialCut s → (changes s w : ℝ) ≤ 2 * Cf * mass G s (real x))
    (ht : Correct B oracle) (hb : B.Nonempty) (hex : HasExchange B) (hx : ∀ s, NontrivialCut s → 1 ≤ mass G s (real x))
    (hd : ∀ i, 0 ≤ real d i) (hdx : ∀ i, real d i ≤ real x i)
    (hr : RankBounds B (real d)) (hp : ∀ i, 0 ≤ real p i)
    (he : (0:ℝ) < η) (hu : (η:ℝ) < 1) (hf : 0 < Cf) (hΛ : 1 ≤ Λ) :
    let plan := A.trial G w p d η Λ
    let I := plan.run oracle
    plan.cost oracle ≤ A.trialBudget η ∧ I ∈ independentSets B ∧
      (Λ₀ ≤ Λ → (1-(η:ℝ))*cost (real p) (real d) ≤ cost (real p) (incidence I)) ∧
      G.Thin (prizeConstant Cf Λ / (η:ℝ)^20) (real x) I := by
  have hP : 0 ≤ cost (real p) (real d) :=
    sum_nonneg fun i _ => mul_nonneg (hp i) (hd i)
  rw [trial]
  split
  · rename_i hz
    obtain ⟨T,hT⟩ := hb
    refine ⟨Nat.zero_le _,⟨T,hT,empty_subset _⟩,?_,small hx hf he hu Λ _ (by simp [Plan.run])⟩
    simp [Plan.run,← value_cast,hz,cost_incidence]
  rename_i hz
  have hpos : 0 < cost (real p) (real d) := hP.lt_of_ne (by
    rw [← value_cast]; exact (Rat.cast_ne_zero.mpr hz).symm)
  split
  · rename_i h
    let i := (large p d).min' h
    have hi : i ∈ large p d := min'_mem _ _
    obtain ⟨hd',hp'⟩ := (mem_filter.mp hi).2
    have hdi : 0 < real d i := by unfold real; exact_mod_cast hd'
    have hpi : cost (real p) (real d) ≤ real p i := by
      rw [← value_cast]; exact Rat.cast_le.mpr hp'
    refine ⟨Nat.zero_le _,singleton_independent hb hr i hdi,?_,
      small hx hf he hu Λ _ (by simp [Plan.run])⟩
    intro _
    rw [Plan.run,cost_incidence,sum_singleton]
    exact (mul_le_of_le_one_left hP (by linarith)).trans hpi
  rename_i h
  have hsmall (i) (hi : 0 < real d i) : real p i < cost (real p) (real d) := by
    by_contra! hh
    rw [← value_cast] at hh
    exact h ⟨i,mem_filter.mpr ⟨mem_univ _,by unfold real at hi; exact_mod_cast hi,
      Rat.cast_le.mp hh⟩⟩
  let j := height η (live p d).card
  have hj : 4 * ((active (real p) (real d)).card:ℝ) ≤ η * 2^j := by
    rw [← live_eq]
    exact height_le he _
  have hstart := initial_grid_at hr hp hd hpos hsmall hj
  rw [← start_values hd] at hstart
  obtain ⟨hy,hg,hy0,hle,hp'⟩ := hstart
  obtain ⟨hq,hi,hpr,hcuts⟩ := A.levels_spec (G := G) hw ht hb hex hp he hu hΛ j
    (start p d j) hy hy0
  exact ⟨hq.trans (sum_le_sum_of_subset_of_nonneg
    (range_mono (height_mono he p d)) (fun _ _ _ => Nat.zero_le _)),hi,
    trial_bounds G w hc hx he hu hg hle hdx hP hp' hpr hcuts⟩

end Half
end ThinTrees.PrizeAlgorithm
