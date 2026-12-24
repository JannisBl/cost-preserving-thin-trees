module

public import ThinTrees.PrizeConstruction
public import ThinTrees.AlgorithmicRoutine

@[expose] public section

/-! # From the rational optimization interfaces to cost and marginals

The oracle works for every signed rational objective. Its cost guarantee
and the sparse rational marginal representation use the very same cut
constant. The master ellipsoid receives only the incidence rows of
the trees it collected.
-/

namespace ThinTrees.PrizeAlgorithm
open Marginal CostLP MoveSearch

variable {n m Λ₀ : ℕ} {Cf C : ℝ} {G : Graph n m} {x : QVector m}

structure Guarantee (G : Graph n m) (C : ℝ) (x : QVector m) (D : Ellipsoid) (basic : BasicLP)
    (oracle : QVector m → Label m) : Prop where
  signed : ∀ c, let T := oracle c
    T ∈ G.trees ∧ incidence T ∈ G.face (real x) ∧ G.Thin C (real x) T ∧
      cost (real c) (incidence T) ≤ cost (real c) (real x)
  calls : (collect D x oracle (limit D x)).length ≤ limit D x
  columns_bound : (columns x (collect D x oracle (limit D x))).card ≤ limit D x
  query_bits : ∀ T ∈ collect D x oracle (limit D x),
    Encoded (Marginal.bits x + 1) (normal x T) ∧ ∃ c, Encoded (limit D x) c ∧ oracle c = T
  marginals : Basic x (columns x (collect D x oracle (limit D x))) (compute D basic x oracle)
  sparse : (compute D basic x oracle).support.card ≤ max 1 m
  trees : ∀ T ∈ (compute D basic x oracle).support,
    T ∈ G.trees ∧ incidence T ∈ G.face (real x) ∧ G.Thin C (real x) T
  rational : RationalMarginals G C (real x)

noncomputable def combined (Cf : ℝ) (Λ₀ : ℕ) := 2*(Cf + constant Cf Λ₀ / (1/2)^20)

theorem combined_pos (hf : 0 < Cf) (Λ₀ : ℕ) : 0 < combined Cf Λ₀ := by
  have := constant_pos hf Λ₀
  unfold combined
  positivity

theorem Half.guarantee (A : Half m Λ₀) (F : FaceRoutine G Cf)
    (hn : 0 < n) (hf : 0 < Cf) (hΛ : 1 ≤ Λ₀) (L : CutRoutine m) (lp : PrimalDual)
    (D : Ellipsoid) (basic : BasicLP) (hx : real x ∈ G.poly) :
    Guarantee G (combined Cf Λ₀) x D basic ((A.components F hn hf hΛ).oracle L lp x) := by
  have hp := constant_pos hf Λ₀
  obtain ⟨_,_,hr,hc,hs,hb,hm,hs',ht,hrat⟩ :=
    (A.components F hn hf hΛ).construction L lp D basic hn (by positivity) hx
  refine ⟨fun c => ?_,hc,hs,hb,hm,hs',ht,hrat⟩
  obtain ⟨T,hT,hEq,hface,hthin⟩ := hr.good c
  refine ⟨?_,?_,?_,hr.cheap c⟩ <;> rw [incidence_injective hEq]
  · exact hT
  · exact hEq ▸ hface
  · exact hthin

theorem rational_reduction (hls : SpannerInput) (hf : 0 < Cf) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n m : ℕ} (G : Graph n m), 0 < n →
      Oracles m → FaceRoutine G Cf → CutRoutine m → PrimalDual →
      ∀ (D : Ellipsoid) (basic : BasicLP) (x : QVector m), real x ∈ G.poly →
        ∃ oracle, Guarantee G C x D basic oracle := by
  obtain ⟨Λ₀,hΛ,hA⟩ := half_of_oracles hls
  refine ⟨combined Cf Λ₀,combined_pos hf Λ₀,?_⟩
  intro n m G hn o F L lp D basic x hx
  obtain ⟨A⟩ := hA m o
  exact ⟨_,A.guarantee F hn hf hΛ L lp D basic hx⟩

end ThinTrees.PrizeAlgorithm
