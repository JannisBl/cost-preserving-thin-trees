module

public import ThinTrees.PrizeReduction

@[expose] public section

/-! # Uniform rational prize guarantee for all accuracies

The power search and the execution plan work at every rational η in
(0,1). The unknown cutoff occurs only in the analysis. A single prize
constant serves all these accuracies and also yields the signed cost
and marginal guarantees at η = 1/2.
-/

namespace ThinTrees.PrizeAlgorithm
open Marginal MoveSearch CostLP Finset
variable {n m Λ₀ : ℕ} {Cf K : ℝ} {G : Graph n m}

def calls (o : Oracles m) (η : ℚ) :=
  (Nat.clog 2 m + 1) * (∑ i ∈ range (height η m), 2*m^3*(o.queries (2^i)+1)*m) + m

theorem calls_le (o : Oracles m) (η : ℚ) (q : ℕ)
    (hq : ∀ i < height η m, o.queries (2^i) ≤ q) :
    calls o η ≤ (Nat.clog 2 m + 1) * (height η m * (2*m^3*(q+1)*m)) + m := by
  refine Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) _
  calc
    _ ≤ ∑ _i ∈ range (height η m), 2*m^3*(q+1)*m := by
      refine sum_le_sum fun i hi => ?_
      have h := hq i (mem_range.mp hi)
      gcongr
    _ = _ := by simp

theorem parameters (η : ℚ) (he : (0:ℝ) < η) (hu : (η:ℝ) < 1)
    {m i : ℕ} (hi : i < height η m) :
    (η:ℝ) * 2^(i+1) < 8*m ∧ (accuracy η i)⁻¹ = 16*((i:ℚ)+1)^2/η := by
  have hm : 0 < m := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at hi
    simp [height] at hi
  constructor
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi) he.le) (height_lt he hu hm)
  rw [accuracy,inv_div]

def PrizeGuarantee (G : Graph n m) (K : ℝ) (o : Oracles m)
    (solve : QVector m → QVector m → QVector m → ℚ → IndependencePlan m (Label m)) : Prop :=
  ∀ (η : ℚ), (0:ℝ) < η → (η:ℝ) < 1 →
    ∀ (x d p : QVector m), real x ∈ G.poly → (∀ i, 0 ≤ real d i) →
      (∀ i, real d i ≤ real x i) → (∀ i, 0 ≤ real p i) →
    ∀ B : Set (Label m), B.Nonempty → HasExchange B → real d ∈ independencePoly B →
    ∀ oracle, MoveSearch.Correct B oracle →
      let plan := solve x d p η
      let I := plan.run oracle
      plan.cost oracle ≤ calls o η ∧ I ∈ independentSets B ∧
        (1-(η:ℝ))*cost (real p) (real d) ≤ cost (real p) (incidence I) ∧
        G.Thin (K/(η:ℝ)^20) (real x) I

theorem Half.prize_guarantee (A : Half m Λ₀) (F : FaceRoutine G Cf)
    (hn : 0 < n) (hf : 0 < Cf) (hΛ : 1 ≤ Λ₀) (o : Oracles m) (hq : A.queries = o.queries) :
    PrizeGuarantee G (constant Cf Λ₀) o (A.solve F) := by
  intro η he hu x d p hx hd hdx hp B hb hex hi oracle ht
  have hs := A.solve_spec F hn hf hΛ hx ht hb hex hd hdx hi hp he hu
  unfold Half.queryBound Half.trialBudget Half.budget at hs
  rw [hq] at hs
  exact hs

/-- Both the algorithm and its query envelope refer to the supplied
optimizer implementations. The very same plan handles all independent
families and all rational accuracies before specialization for cost. -/
theorem uniform_reduction (hls : SpannerInput) (hf : 0 < Cf) :
    ∃ Λ₀ : ℕ, 1 ≤ Λ₀ ∧ 0 < constant Cf Λ₀ ∧ 0 < combined Cf Λ₀ ∧
      ∀ {n m : ℕ} (G : Graph n m) (hn : 0 < n) (o : Oracles m) (F : FaceRoutine G Cf),
        ∃ A : Half m Λ₀, A.queries = o.queries ∧ A.run = o.run ∧
          PrizeGuarantee G (constant Cf Λ₀) o (A.solve F) ∧
          ∀ (hΛ : 1 ≤ Λ₀) (L : CutRoutine m) (lp : PrimalDual)
            (D : Ellipsoid) (basic : BasicLP) (x : QVector m), real x ∈ G.poly →
              Guarantee G (combined Cf Λ₀) x D basic ((A.components F hn hf hΛ).oracle L lp x) := by
  obtain ⟨Λ₀,hΛ,hA⟩ := half_exact hls
  refine ⟨Λ₀,hΛ,constant_pos hf Λ₀,combined_pos hf Λ₀,?_⟩
  intro n m G hn o F
  obtain ⟨A,hq,hr⟩ := hA m o
  exact ⟨A,hq,hr,A.prize_guarantee F hn hf hΛ o hq,
    fun hΛ L lp D basic _ hx => A.guarantee F hn hf hΛ L lp D basic hx⟩

theorem rational_prize (hls : SpannerInput) (hf : 0 < Cf) :
    ∃ K : ℝ, 0 < K ∧ ∀ {n m : ℕ} (G : Graph n m), 0 < n →
      ∀ o : Oracles m, FaceRoutine G Cf → ∃ solve, PrizeGuarantee G K o solve := by
  obtain ⟨Λ₀,_,hK,_,h⟩ := uniform_reduction hls hf
  refine ⟨constant Cf Λ₀,hK,?_⟩
  intro n m G hn o F
  obtain ⟨A,_,_,hA,_⟩ := h G hn o F
  exact ⟨_,hA⟩

end ThinTrees.PrizeAlgorithm
