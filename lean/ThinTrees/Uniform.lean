module

public import ThinTrees.PrizeReduction

@[expose] public section
/-! # Using the same absolute constant for both input domains -/

noncomputable section
namespace ThinTrees
open Marginal PrizeAlgorithm
variable {n m : ℕ} {G : Graph n m} {x : EdgeVec m} {C D : ℝ}

theorem Graph.Thin.weaken {T : Label m} (ht : G.Thin C x T) (hx : x ∈ G.poly)
    (h : C ≤ D) : G.Thin D x T := by
  intro s hs
  exact (ht s hs).trans (mul_le_mul_of_nonneg_right h
    (Finset.sum_nonneg fun i _ => G.nonneg hx i))

theorem Graph.good_mono (hx : x ∈ G.poly) (h : C ≤ D) :
    G.good C x ⊆ G.good D x := by
  rintro _ ⟨T,hT,rfl,hf,ht⟩
  exact ⟨T,hT,rfl,hf,ht.weaken hx h⟩

theorem CostRounding.weaken (hc : CostRounding G C x) (hx : x ∈ G.poly)
    (h : C ≤ D) : CostRounding G D x := by
  intro c
  obtain ⟨y,hy,hc⟩ := hc c
  exact ⟨y,Graph.good_mono hx h hy,hc⟩

theorem PrizeAlgorithm.Guarantee.weaken {z : QVector m} {E : Ellipsoid}
    {lp : BasicLP} {oracle : QVector m → Label m}
    (hc : Guarantee G C z E lp oracle) (hx : real z ∈ G.poly)
    (h : C ≤ D) : Guarantee G D z E lp oracle := by
  refine ⟨?_,hc.calls,hc.columns_bound,hc.query_bits,hc.marginals,hc.sparse,?_,?_⟩
  · intro c
    obtain ⟨ht,hf,hthin,hcost⟩ := hc.signed c
    exact ⟨ht,hf,hthin.weaken hx h,hcost⟩
  · intro T ht
    obtain ⟨ht,hf,hthin⟩ := hc.trees T ht
    exact ⟨ht,hf,hthin.weaken hx h⟩
  · obtain ⟨s,w,hs,hw,hpos,h1,hm⟩ := hc.rational
    exact ⟨s,w,hs,fun y hy => Graph.good_mono hx h (hw y hy),hpos,h1,hm⟩

end ThinTrees
