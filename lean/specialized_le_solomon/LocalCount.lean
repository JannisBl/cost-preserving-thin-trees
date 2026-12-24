module

public import specialized_le_solomon.Basic

@[expose] public section

/-! Counting the short edges of one cluster by the decrease of its potential.

For each fixed left endpoint, the savings over the path of old clusters
are separated, even if the edge weights are in a different order from
the right endpoints. This is the part of the counting argument that
uses the greedy order.
-/

namespace ThinTrees.LS.Local
open Finset
open scoped Classical

variable {I E : Type} {μ Δ : ℝ}

/-- Count values at least one mesh apart in an interval open at zero. -/
theorem count_separated (S : Finset E) (p : E → ℝ)
    (hμ : 0 < μ) (hΔ : 0 ≤ Δ)
    (hp : ∀ e ∈ S, μ ≤ p e ∧ p e ≤ Δ)
    (hd : ∀ e ∈ S, ∀ f ∈ S, e ≠ f → p e + μ ≤ p f ∨ p f + μ ≤ p e) :
    S.card * μ ≤ Δ := by
  induction S using Finset.strongInductionOn generalizing Δ with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | h
    · simpa using hΔ
    obtain ⟨f,hf,hmax⟩ := S.exists_max_image p h
    have h' := ih _ (erase_ssubset hf) (sub_nonneg.mpr (hp f hf).1)
      (fun e he => by
        obtain ⟨hne,he⟩ := mem_erase.mp he
        refine ⟨(hp e he).1,le_sub_iff_add_le.mpr ?_⟩
        rcases hd e he f hf hne with he' | he'
        · exact he'
        · linarith [hmax e he])
      (fun e he g hg => hd e (mem_of_mem_erase he) g (mem_of_mem_erase hg))
    rw [← card_erase_add_one hf, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith [(hp f hf).2]

/-- Sum bounds on all clusters incident to an edge. Edges may be covered
more than once. -/
theorem count_cover (S : Finset E) (A : Finset I) (T : I → Finset E)
    (hμ : 0 ≤ μ) (hc : ∀ e ∈ S, ∃ i ∈ A, e ∈ T i)
    (ht : ∀ i ∈ A, (T i).card * μ ≤ Δ) :
    S.card * μ ≤ A.card * Δ := by
  have h : S ⊆ A.biUnion T := fun e he => mem_biUnion.mpr (hc e he)
  have h₁ : (S.card : ℝ) ≤ ∑ i ∈ A, ((T i).card : ℝ) := by
    exact_mod_cast (card_le_card h).trans card_biUnion_le
  calc
    _ ≤ (∑ i ∈ A, ((T i).card : ℝ)) * μ := mul_le_mul_of_nonneg_right h₁ hμ
    _ = ∑ i ∈ A, ((T i).card : ℝ) * μ := sum_mul ..
    _ ≤ ∑ _i ∈ A, Δ := sum_le_sum ht
    _ = _ := by simp

end ThinTrees.LS.Local
