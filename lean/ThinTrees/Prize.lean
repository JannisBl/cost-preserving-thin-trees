module

public import ThinTrees.Doubling
public import ThinTrees.Rational

@[expose] public section
/-! # Theorem 1.4 from Theorem 1.3 and Lemma 3.1

The same constant works simultaneously for all accuracies and graphs.
The algorithm tries powers of two and uses matroid greedy as a fallback. -/

noncomputable section
namespace ThinTrees

def PrizeAt (η Cp : ℝ) : Prop :=
  ∀ {n m : ℕ}, 0 < n → ∀ (G : Graph n m) (x : EdgeVec m), x ∈ G.poly →
    ∀ B : Set (Finset (Fin m)), B.Nonempty → HasExchange B →
    ∀ d : EdgeVec m, (∀ e, 0 ≤ d e) → (∀ e, d e ≤ x e) → d ∈ independencePoly B →
    ∀ p : EdgeVec m, (∀ e, 0 ≤ p e) →
      ∃ I ∈ independentSets B,
        (1 - η) * cost p d ≤ cost p (incidence I) ∧ G.Thin Cp x I

def PrizeForest : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ η : ℝ, 0 < η → η < 1 → PrizeAt η (K / η^20)

def prizeConstant (Cf : ℝ) (Λ : ℕ) := Real.exp 1 * (1 + momentBound * Λ * (2 * Cf))

theorem prizeConstant_one {Cf : ℝ} (hf : 0 < Cf) (Λ : ℕ) : 1 ≤ prizeConstant Cf Λ := by
  unfold prizeConstant
  have := momentBound_nonneg
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num))
    (le_add_of_nonneg_right (by positivity))

variable {n m : ℕ} {p d x : EdgeVec m} {η Cf : ℝ} {B : Set (Finset (Fin m))}

theorem singleton_independent (hb : B.Nonempty) (hd : RankBounds B d)
    (i : Fin m) (hi : 0 < d i) : {i} ∈ independentSets B := by
  obtain ⟨T,ht,heq⟩ := baseRank_attained hb {i}
  refine ⟨T,ht,Finset.singleton_subset_iff.mpr ?_⟩
  by_contra hn
  have hh := hd {i}
  rw [← heq, Finset.inter_singleton_of_notMem hn] at hh
  simp at hh
  exact hi.not_ge hh

theorem trial_bounds {Λ₀ Λ : ℕ} (G : Graph n m) (w : List (Fin n))
    (ht : ∀ s, NontrivialCut s → (changes s w : ℝ) ≤ 2 * Cf * mass G s x)
    (hx : ∀ s, NontrivialCut s → 1 ≤ mass G s x) (he : 0 < η) (hu : η < 1)
    {j : ℕ} {y : EdgeVec m} {I : Finset (Fin m)}
    (hg : OnGrid (2^j) y) (hle : ∀ i, y i ≤ d i)
    (hdx : ∀ i, d i ≤ x i) (hP : 0 ≤ cost p d)
    (hstart : (1-η/4) * cost p d ≤ cost p y)
    (hpr : Λ₀ ≤ Λ → (1 - 2 * losses η j) * cost p y ≤ cost p (incidence I))
    (hcuts : ∀ s, mass G s (incidence I) ≤
        Real.exp (4 * losses η j) * (mass G s y + charges η Λ j * changes s w)) :
    (Λ₀ ≤ Λ → (1 - η) * cost p d ≤ cost p (incidence I)) ∧
      G.Thin (prizeConstant Cf Λ / η^20) x I := by
  have hη : η^20 ≤ 1 := pow_le_one₀ he.le hu.le
  constructor
  · intro hlam
    have hl := loss_bound he j
    have ha : 0 ≤ 1 - 2 * losses η j := by linarith
    have hb : 1 - η ≤ (1 - 2 * losses η j) * (1 - η/4) := by
      nlinarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ 1 - η/4 by linarith)]
    exact (mul_le_mul_of_nonneg_right hb hP).trans (by
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left hstart ha).trans (hpr hlam))
  · intro s hs
    have hcost : mass G s y ≤ mass G s x :=
      Finset.sum_le_sum fun i _ => (hle i).trans (hdx i)
    have hxl := zero_le_one.trans (hx s hs)
    have hyl := mass_nonneg G s (grid_nonneg (by positivity) hg)
    have hc := charges_nonneg he Λ j
    have heq := charges_bound he Λ j
    have hE : Real.exp (4 * losses η j) ≤ Real.exp 1 :=
      Real.exp_le_exp.mpr (by linarith [loss_bound he j])
    calc
      _ ≤ _ := hcuts s
      _ ≤ Real.exp 1 * (mass G s x / η^20 +
          (momentBound * Λ / η^20) * (2 * Cf * mass G s x)) := by
        apply mul_le_mul hE _ (by positivity) (Real.exp_pos _).le
        refine add_le_add (hcost.trans ?_) (mul_le_mul heq (ht s hs)
          (Nat.cast_nonneg _) (hc.trans heq))
        rw [le_div_iff₀ (by positivity)]
        exact mul_le_of_le_one_right hxl hη
      _ = _ := by unfold prizeConstant mass; ring

theorem prize_trial {Λ₀ Λ : ℕ} (hh : HalvingAt Λ Λ₀)
    (hf : 0 < Cf) (G : Graph n m) (w : List (Fin n)) (hw : ∀ v, v ∈ w)
    (ht : ∀ s, NontrivialCut s → (changes s w : ℝ) ≤ 2 * Cf * mass G s x)
    (hx : x ∈ G.poly) (hB : B.Nonempty) (hex : HasExchange B) (hd : ∀ i, 0 ≤ d i)
    (hdx : ∀ i, d i ≤ x i) (hr : RankBounds B d)
    (hp : ∀ i, 0 ≤ p i) (he : 0 < η) (hu : η < 1) :
    ∃ I ∈ independentSets B, (Λ₀ ≤ Λ → (1 - η) * cost p d ≤ cost p (incidence I)) ∧
      G.Thin (prizeConstant Cf Λ / η^20) x I := by
  have hη : η^20 ≤ 1 := pow_le_one₀ he.le hu.le
  have hC : 1 ≤ prizeConstant Cf Λ / η^20 := by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact hη.trans (prizeConstant_one hf Λ)
  have hP : 0 ≤ cost p d := Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hd i)
  have small (I : Finset (Fin m)) (hi : I.card ≤ 1) : G.Thin (prizeConstant Cf Λ / η^20) x I := by
    intro s hs
    rw [incidence_sum]
    have ha : ((I ∩ G.cut s).card : ℝ) ≤ 1 := by
      exact_mod_cast (Finset.card_le_card Finset.inter_subset_left).trans hi
    exact ha.trans (one_le_mul_of_one_le_of_one_le hC (G.cut_lower hx s hs))
  rcases hP.eq_or_lt with hzero | hpos
  · obtain ⟨T,hT⟩ := hB
    exact ⟨∅,⟨T,hT,Finset.empty_subset _⟩,by simp [← hzero,cost_incidence],small ∅ (by simp)⟩
  by_cases hs : ∀ i, 0 < d i → p i < cost p d
  case neg =>
    push Not at hs
    obtain ⟨i,hi,hpi⟩ := hs
    refine ⟨{i}, singleton_independent hB hr i hi, ?_, small {i} (by simp)⟩
    intro _
    rw [cost_incidence,Finset.sum_singleton]
    linarith only [hpi,mul_pos he hpos]
  obtain ⟨j,y,hy,hg,hy0,hle,hstart⟩ := initial_grid hr hp hd hpos hs he hu
  obtain ⟨I,hi,hpr,hcuts⟩ := prize_levels hh G w hw hB hex hp he hu j y hy hg hy0
  exact ⟨I,hi,trial_bounds G w ht (G.cut_lower hx) he hu hg hle hdx hP hstart hpr hcuts⟩

def RationalPrizeAt (η : ℚ) (Cp : ℝ) : Prop :=
  ∀ {n m : ℕ}, 0 < n → ∀ (G : Graph n m) (x : EdgeVec m), RationalPoint x → x ∈ G.poly →
    ∀ B : Set (Finset (Fin m)), B.Nonempty → HasExchange B →
    ∀ d : EdgeVec m, RationalPoint d → (∀ e, 0 ≤ d e) → (∀ e, d e ≤ x e) →
      d ∈ independencePoly B →
    ∀ p : EdgeVec m, RationalPoint p → (∀ e, 0 ≤ p e) →
      ∃ I ∈ independentSets B,
        (1 - (η:ℝ)) * cost p d ≤ cost p (incidence I) ∧ G.Thin Cp x I

def RationalPrizeForest : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ η : ℚ, 0 < η → η < 1 → RationalPrizeAt η (K/(η:ℝ)^20)

theorem prize_of_halving (hf : FacePreservingTree) (hh : Halving) : RationalPrizeForest := by
  obtain ⟨Cf, hcf, face⟩ := hf
  obtain ⟨Λ, hΛ, half⟩ := hh
  let K := prizeConstant Cf (2*Λ) + Λ
  have hK : 0 < K := by
    have := prizeConstant_one hcf (2*Λ)
    unfold K
    linarith [Nat.cast_nonneg (α := ℝ) Λ]
  refine ⟨K,hK,?_⟩
  intro q hq hqu n m hn G x _ hx B hb hex d _ hd hdx hind p _ hp
  let η : ℝ := q
  have he : 0 < η := by unfold η; exact_mod_cast hq
  have hu : η < 1 := by unfold η; exact_mod_cast hqu
  obtain ⟨T, ht, hthin⟩ := face hn G x hx
  obtain ⟨w,hw,hwalk⟩ := covering_tour hn G T ht.1.1
  have hw' (s) (hs : NontrivialCut s) : (changes s w : ℝ) ≤ 2 * Cf * mass G s x := by
    rw [mul_assoc]
    exact (hwalk s).trans (mul_le_mul_of_nonneg_left (hthin s hs) (by norm_num))
  choose I hi hpr hc using fun j : ℕ => prize_trial (half (2^j) (Nat.one_le_pow _ _ (by decide))) hcf
    G w hw hw' hx hb hex hd hdx (rank_of_independencePoly hind) hp he hu
  let pass (j) := decide ((1 - η) * cost p d ≤ cost p (incidence (I j)))
  have hpass (j) (h : Λ ≤ 2^j) : pass j = true := decide_eq_true (hpr j h)
  have hh := doubling m Λ hΛ pass hpass
  cases hhit : firstHit pass 0 (Nat.clog 2 m + 1) with
  | some j =>
    rw [hhit] at hh
    obtain ⟨_,hmax,hgood⟩ := hh
    refine ⟨I j,hi j,of_decide_eq_true hgood,fun s hs => (hc j s hs).trans ?_⟩
    apply mul_le_mul_of_nonneg_right _ (mass_nonneg G s (G.nonneg hx))
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine le_trans ?_ (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) Λ))
    have hM := momentBound_nonneg
    unfold prizeConstant
    gcongr
  | none =>
    rw [hhit] at hh
    have hsmall : m < Λ := hh
    obtain ⟨hg,hv⟩ := Greedy.fallback B p hb hex hp hind
    have hP : 0 ≤ cost p d := Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hd i)
    refine ⟨_,hg,le_trans (mul_le_of_le_one_left hP (by linarith)) hv,fun s hs => ?_⟩
    rw [incidence_sum]
    have ha : (m:ℝ) ≤ K := by
      have hl : (m:ℝ) < Λ := by exact_mod_cast hsmall
      unfold K
      linarith [prizeConstant_one hcf (2*Λ)]
    calc
      _ ≤ (m:ℝ) := Nat.cast_le.mpr (by simpa using Finset.card_le_univ (Greedy.best B p ∩ G.cut s))
      _ ≤ K := ha
      _ ≤ K / η^20 := by
        rw [le_div_iff₀ (by positivity)]
        exact mul_le_of_le_one_right hK.le (pow_le_one₀ he.le hu.le)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (G.cut_lower hx s hs)

theorem PrizeForest.half (hp : PrizeForest) : HalfPrizeForest := by
  obtain ⟨K,hK,hpr⟩ := hp
  refine ⟨K / (1/2)^20, by positivity, ?_⟩
  intro n m hn G x hx B hb hex d hd hdx hind p hpos
  obtain ⟨I,hi,hp',hc⟩ := hpr (1/2) (by norm_num) (by norm_num)
    hn G x hx B hb hex d hd hdx hind p hpos
  exact ⟨I,hi,by linarith,hc⟩

end ThinTrees
