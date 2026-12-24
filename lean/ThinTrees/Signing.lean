module

public import ThinTrees.Scale
public import ThinTrees.Bounds
public import ThinTrees.Halving

@[expose] public section
/-! # One level of the proof of Theorem 1.4
Use the legal moves on exactly the odd coordinates, delete increments
and rescale by the new denominator. -/

noncomputable section
namespace ThinTrees

variable {n m : ℕ}

private theorem odd_split (v : Fin m → ℕ) :
    ∃ (a : Fin m → ℕ) (O : Finset (Fin m)), v = counts a ∅ O := by
  let O := Finset.univ.filter fun e => v e % 2 = 1
  refine ⟨fun e => v e / 2, O, ?_⟩
  funext e
  by_cases h : v e % 2 = 1 <;> simp [counts, mark, O, h] <;> omega

private theorem delete_increments {B : Set (Finset (Fin m))} {k : ℕ} {a : Fin m → ℕ}
    {R J : Finset (Fin m)} (h : afterRounding B k a R) (hJ : J ⊆ R) :
    afterRounding B k a J := by
  intro S
  refine le_trans (Finset.sum_le_sum ?_) (h S)
  intro i _
  have hi : mark J i ≤ mark R i := by
    by_cases he : i ∈ J
    · simp [mark, he, hJ he]
    · simp [mark, he]
  exact add_le_add le_rfl hi

private theorem cost_scale {y a b : EdgeVec m} {r t : ℝ}
    (he : ∀ i, r * y i = t * a i + b i) (p : EdgeVec m) :
    r * cost p y = t * cost p a + cost p b := by
  unfold cost
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_left_comm r, he i]
  ring

theorem increment_cuts {Λ : ℕ} (G : Graph n m) (w : List (Fin n))
    {l : List (Ends m)} {O J : Finset (Fin m)} {ε : ℝ} (he : 0 < ε) (hu : ε ≤ 1/16)
    (hchanges : ∀ s : Fin n → Bool, changes (s ∘ G.endpoint) l ≤ changes s w)
    (hcut : HalfCuts l O J ε (Λ / ε^20)) :
    ∀ s, mass G s (incidence J) ≤
      (1/2 + 2 * ε) * mass G s (incidence O) + 2 * (Λ / ε^20) * changes s w := by
  intro s
  have hc := hcut (s ∘ G.endpoint)
  rw [G.separated_cut] at hc
  have hc' : (changes (s ∘ G.endpoint) l : ℝ) ≤ changes s w := by exact_mod_cast hchanges s
  have hpos : (0:ℝ) ≤ (Λ : ℝ) / ε^20 := by positivity
  have hco : 1/2 + ε ≤ (1-ε) * (1/2 + 2*ε) := by nlinarith
  have hm0 := mass_nonneg G s (y := incidence O) (by intro i; unfold incidence; split <;> simp)
  apply (mul_le_mul_iff_right₀ (show 0 < 1-ε by linarith)).mp
  unfold mass at hm0 ⊢
  have h2 : (1:ℝ) ≤ (1-ε)*2 := by linarith
  linarith only [hc, mul_le_mul_of_nonneg_left hc' hpos, mul_le_mul_of_nonneg_right hco hm0,
    mul_le_mul_of_nonneg_right h2 (mul_nonneg hpos (Nat.cast_nonneg (α := ℝ) (changes s w)))]

private theorem sign_odd {Λ₀ Λ : ℕ} (hh : HalvingAt Λ Λ₀)
    (G : Graph n m) (w : List (Fin n)) (hw : ∀ v, v ∈ w)
    (O : Finset (Fin m)) (ok : Finset (Fin m) → Prop) (hm : Moves ok O ∅)
    (p : EdgeVec m) (hp : ∀ i, 0 ≤ p i) (hpo : ∀ i ∈ O, 0 < p i)
    {ε : ℝ} (he : 0 < ε) (hu : ε ≤ 1/16) :
    ∃ R J, R ⊆ O ∧ ok R ∧ J ⊆ R ∧
      (Λ₀ ≤ Λ → (1/2 - ε) * cost p (incidence O) ≤ cost p (incidence J)) ∧
      ∀ s, mass G s (incidence J) ≤
        (1/2 + 2 * ε) * mass G s (incidence O) + 2 * (Λ / ε^20) * changes s w := by
  rcases O.eq_empty_or_nonempty with h | h
  · subst O
    have hok : ok ∅ := by
      cases hm with
      | done h => exact h
      | single h => simp at h
      | pair h => simp at h
    refine ⟨∅, ∅, by simp, hok, by simp, by simp [cost_incidence], ?_⟩
    intro s
    simp [mass, incidence]
    positivity
  obtain ⟨l, hl, hchanges⟩ := G.order_endpoints w hw O
  obtain ⟨R,J,hr,hk,hj,hpr,hcut⟩ := hh O h l hl p hp hpo ε he hu ok hm
  exact ⟨R,J,hr,hk,hj,hpr,increment_cuts G w he hu hchanges hcut⟩

def rounded {m : ℕ} (k : ℕ) (a : Fin m → ℕ) (J : Finset (Fin m)) : EdgeVec m :=
  fun i => ((a i + mark J i : ℕ) : ℝ) / k

theorem round_increments {Λ₀ Λ : ℕ} (G : Graph n m) (w : List (Fin n))
    {B : Set (Finset (Fin m))} {p : EdgeVec m} (hp : ∀ i, 0 ≤ p i)
    {η : ℝ} (he : 0 < η) {j : ℕ} {y : EdgeVec m} {a : Fin m → ℕ}
    {O R J : Finset (Fin m)}
    (hv : ∀ i, ((2 * 2^j : ℕ) : ℝ) * y i = (counts a ∅ O i : ℝ))
    (hyz : ∀ i, p i = 0 → a i = 0 ∧ i ∉ O)
    (hr : R ⊆ O) (hok : afterRounding B (2^j) a R) (hj : J ⊆ R)
    (hpr : Λ₀ ≤ Λ → (1/2 - eps η j) * cost p (incidence O) ≤ cost p (incidence J))
    (ht : ∀ s, mass G s (incidence J) ≤
      (1/2 + 2 * eps η j) * mass G s (incidence O) + 2 * (Λ / eps η j ^ 20) * changes s w) :
    let z := rounded (2^j) a J
    RankBounds B z ∧ OnGrid (2^j) z ∧ (∀ i, p i = 0 → z i = 0) ∧
      (Λ₀ ≤ Λ → (1 - 2 * eps η j) * cost p y ≤ cost p z) ∧
      ∀ s, mass G s z ≤ (1 + 4 * eps η j) * mass G s y + charge η Λ j * changes s w := by
  let k : ℕ := 2 ^ j
  have hk : 0 < k := by unfold k; positivity
  have hg0 := eps_pos he j
  have hJ := delete_increments hok hj
  let u : EdgeVec m := fun i => (a i : ℝ)
  let v' : Fin m → ℕ := fun i => a i + mark J i
  let z : EdgeVec m := fun i => (v' i : ℝ) / k
  have hkr : 0 < (k : ℝ) := by exact_mod_cast hk
  have hz (i : Fin m) : (k : ℝ) * z i = (v' i : ℝ) := by
    unfold z
    rw [mul_comm, div_mul_cancel₀ _ hkr.ne']
  have hy' (i : Fin m) : (2 * (k : ℝ)) * y i = 2 * u i + incidence O i := by
    by_cases hi : i ∈ O <;> simpa [counts, mark, u, k, incidence, hi] using hv i
  have hz' (i : Fin m) : (k : ℝ) * z i = 1 * u i + incidence J i := by
    rw [hz, one_mul]
    simp only [v', Nat.cast_add, cast_mark, u]
  change RankBounds B z ∧ OnGrid (2^j) z ∧ (∀ i, p i = 0 → z i = 0) ∧
      (Λ₀ ≤ Λ → (1 - 2 * eps η j) * cost p y ≤ cost p z) ∧
      ∀ s, mass G s z ≤ (1 + 4 * eps η j) * mass G s y + charge η Λ j * changes s w
  refine ⟨(rank_iff_fits hk hz).mpr hJ, fun i => ⟨v' i, hz i⟩, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨ha,ho⟩ := hyz i hi
    have hnot : i ∉ J := fun h => ho (hr (hj h))
    simp [z,v',ha,mark,hnot]
  · intro hlam
    have h1 := cost_scale hy' p
    have h2 := cost_scale hz' p
    have h0 : 0 ≤ cost p u := Finset.sum_nonneg fun i _ =>
      mul_nonneg (hp i) (Nat.cast_nonneg _)
    apply (mul_le_mul_iff_right₀ hkr).mp
    have h3 := congrArg (fun t : ℝ => eps η j * t) h1
    linarith only [h1, h2, h3, hpr hlam, mul_nonneg hg0.le h0]
  · intro s
    have h1 := cost_scale hy' (incidence (G.cut s))
    have h2 := cost_scale hz' (incidence (G.cut s))
    simp only [cost_indicator] at h1 h2
    have h0 : 0 ≤ mass G s u := mass_nonneg G s (fun i => Nat.cast_nonneg _)
    have hc := ht s
    have hch : (k : ℝ) * charge η Λ j = 2 * (Λ / eps η j ^ 20) := by
      simp only [k,Nat.cast_pow,Nat.cast_ofNat,charge]
      field_simp
    apply (mul_le_mul_iff_right₀ hkr).mp
    unfold mass at hc h0 ⊢
    have h3 := congrArg (fun t : ℝ => eps η j * t) h1
    linarith only [h1, h2, h3, hc, mul_nonneg hg0.le h0,
      congrArg (fun t : ℝ => t * (changes s w : ℝ)) hch]

theorem prize_step {Λ₀ Λ : ℕ} (hh : HalvingAt Λ Λ₀)
    (G : Graph n m) (w : List (Fin n)) (hw : ∀ v, v ∈ w)
    {B : Set (Finset (Fin m))} (hB : B.Nonempty) (hex : HasExchange B)
    (p : EdgeVec m) (hp : ∀ i, 0 ≤ p i) {η : ℝ} (he : 0 < η) (hu : η < 1)
    (j : ℕ) (y : EdgeVec m) (hy : RankBounds B y) (hg : OnGrid (2^(j+1)) y)
    (hy0 : ∀ i, p i = 0 → y i = 0) :
    ∃ z : EdgeVec m, RankBounds B z ∧ OnGrid (2^j) z ∧ (∀ i, p i = 0 → z i = 0) ∧
      (Λ₀ ≤ Λ → (1 - 2 * eps η j) * cost p y ≤ cost p z) ∧
      ∀ s, mass G s z ≤ (1 + 4 * eps η j) * mass G s y + charge η Λ j * changes s w := by
  let k : ℕ := 2 ^ j
  have hk : 0 < k := by unfold k; positivity
  have hg' : OnGrid (2 * k) y := by simpa only [pow_succ', k] using hg
  unfold OnGrid at hg'
  choose v hv using hg'
  obtain ⟨a, O, heq⟩ := odd_split v
  rw [heq] at hv
  have hfit := (rank_iff_fits (show 0 < 2 * k by positivity) hv).mp hy
  have hm := legal_moves hB hex k a O ∅ hfit
  have hyz (i) (hi : p i = 0) : a i = 0 ∧ i ∉ O := by
    have h := hv i
    rw [hy0 i hi,mul_zero] at h
    by_cases hio : i ∈ O <;> simp [counts, mark, hio] at h ⊢ <;> grind
  have hpo (i) (hi : i ∈ O) : 0 < p i :=
    (hp i).lt_of_ne fun h => (hyz i h.symm).2 hi
  have hg0 := eps_pos he j
  obtain ⟨R,J,hr,hok,hj,hpr,ht⟩ := sign_odd hh G w hw O _ hm p hp hpo hg0 (eps_small hu j)
  exact ⟨_,round_increments G w hp he (j := j) hv hyz hr hok hj hpr ht⟩

end ThinTrees
