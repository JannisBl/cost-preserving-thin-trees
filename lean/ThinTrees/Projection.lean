module

public import ThinTrees.Span

@[expose] public section

/-! # Section 2.6. Records per center at one price scale -/

noncomputable section
namespace ThinTrees.Form
open Finset Matrix
variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  {P : Pool T} {Q : Blocks P}

theorem projection (hQ : Test Q) (ht : 0 < t) {r : ℝ} (hr : 0 < r)
    (S : Finset P.Edge) (B : Finset (Vertex n))
    (hS : ∀ e ∈ S, r ≤ price (record P) (gamma t) Q e ∧
      dist (totalTest Q) (eps T) (G.src (P.label e)) (G.dst (P.label e)) ≤ 4*r)
    (hc : ∀ e ∈ S, ∀ a : Vertex n, a = G.src (P.label e) ∨ a = G.dst (P.label e) →
      ∃ b ∈ B, dist (totalTest Q) (eps T) a b ≤ (1/(64 * (gamma t : ℝ))) * r) :
    (S.card : ℝ) ≤ 10 * (gamma t : ℝ) * B.card := by
  let f (b : ↥B) := coord Q b.val
  let W := Submodule.span ℝ (Set.range f)
  have hW : Module.finrank ℝ W ≤ B.card := by
    refine (finrank_span_le_card _).trans ?_
    rw [Set.toFinset_card]
    exact (Fintype.card_range_le f).trans (Fintype.card_coe B).le
  have member {b} (hb : b ∈ B) : coord Q b ∈ W :=
    Submodule.subset_span (Set.mem_range_self (⟨b,hb⟩ : ↥B))
  have hu : 1 ≤ (gamma t : ℝ) := by
    have hn : 0 < gamma t := by unfold gamma; positivity
    exact_mod_cast hn
  have h (e) (he : e ∈ S) : 1 ≤ 10 * (gamma t : ℝ) * leverage W e := by
    obtain ⟨a,ha,hx⟩ := hc e he _ (Or.inl rfl)
    obtain ⟨b,hb,hy⟩ := hc e he _ (Or.inr rfl)
    obtain ⟨hl,hd⟩ := hS e he
    rw [own_coordinate hQ] at hl
    exact near_leverage W hu hr e _ _ _ _ (member ha) (member hb) hl
      ((coordinate_bound hQ _ _).trans hd) ((coordinate_bound hQ _ _).trans hx)
      ((coordinate_bound hQ _ _).trans hy)
  calc
    _ = ∑ _e ∈ S, (1:ℝ) := by simp
    _ ≤ ∑ e ∈ S, 10 * (gamma t : ℝ) * leverage W e := sum_le_sum h
    _ ≤ ∑ e, 10 * (gamma t : ℝ) * leverage W e :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ =>
        mul_nonneg (by positivity) (leverage_nn W e)
    _ ≤ _ := by rw [← mul_sum,sum_leverage]; gcongr

end ThinTrees.Form
