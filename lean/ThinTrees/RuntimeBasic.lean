module

public import ThinTrees.RuntimeBasicStep
public import ThinTrees.RuntimeBasicTime

@[expose] public section

/-! # A polynomial-time basic optimizer

The final point is pinned down by the tight rows. This is the uniqueness
property needed both for a basis extracted by Cramer's rule and for the
affine independence of the marginal support. -/

namespace ThinTrees.DenseLP.Binary
open ThinTrees.DenseLP.Active

variable (P : Machine) {I J : Type} [Fintype I] [Fintype J]
    (is : List I) (js : List J) (A : Matrix I J ℚ) (b : I → ℚ) (c : J → ℚ)
    (hi : is.Nodup) (hi' : ∀ i, i ∈ is) (hj : js.Nodup) (hj' : ∀ k, k ∈ js)

include hi hi' hj hj'

theorem walk [DecidableEq J] (u : J → ℚ) (l : List J)
    (hu : Feasible A b (cast u)) (hn : ∀ x, Feasible A b x → ∀ j, 0 ≤ x j) :
    ∃ z : J → ℚ,
      (l.map (fun j => js.map (-coord j))).foldl
        (refinePoint P (table is js A b c)) (js.map u) = js.map z ∧
      Feasible A b (cast z) ∧ Keeps A b u (cast z) ∧
      ∀ x, Keeps A b z x → ∀ j ∈ l, x j = cast z j := by
  induction l generalizing u with
  | nil => exact ⟨u,rfl,hu,fun _ => id,fun _ _ _ hj => by simp at hj⟩
  | cons j l ih =>
    obtain ⟨v,he,hv,hk,hfix⟩ := next_spec is js A b c P u j hi hi' hj hj' hu hn
    obtain ⟨z,hl,hz,hkeeps,hlfix⟩ := ih v hv
    refine ⟨z,?_,hz,fun i h => hkeeps i (hk i h),?_⟩
    · rw [List.map_cons,List.foldl_cons,he,hl]
    intro x hx k h
    rcases List.mem_cons.mp h with rfl|h
    · exact (hfix x (fun i h => hx i (hkeeps i h))).trans (hfix _ hkeeps).symm
    exact hlfix x hx k h

theorem basic_spec (hf : ∃ x, Feasible A b x)
    (hn : ∀ x, Feasible A b x → ∀ j, 0 ≤ x j) (hc : ∀ j, 0 ≤ c j) :
    ∃ z : J → ℚ, basic P (table is js A b c) = js.map z ∧ Feasible A b (cast z) ∧
      (∀ x, Feasible A b x → obj c (cast z) ≤ obj c x) ∧
      (∀ x, Keeps A b z x → x = cast z) := by
  classical
  obtain ⟨u,he,hu,hm,hk⟩ := ordered_optimal P is js A b c hi hi' hj hj' hf hn hc
  have hu' : first P (table is js A b c) = js.map u := by
    simpa only [first,table,negate,List.map_map,Function.comp_def,Pi.neg_def] using he
  obtain ⟨z,hl,hz,hkeeps,hfix⟩ := walk P is js A b c hi hi' hj hj' u js hu hn
  refine ⟨z,?_,hz,fun x hx => (hk _ hkeeps).le.trans (hm x hx),
    fun x hx => funext fun j => hfix x hx j (hj' j)⟩
  have hl' : (table is js A b c).2.2.length = js.length := List.length_map c
  rw [basic,hl',costs_eq js hj,hu']
  exact hl

end ThinTrees.DenseLP.Binary
