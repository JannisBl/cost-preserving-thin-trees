module

public import ThinTrees.DiscrepancyBlocks

@[expose] public section

/-!
# Upper cut and lower partition bounds for the same signing

The second block consists of the disjoint quotient frames, extended by
zero. A partition in one quotient defines a set F of crossing edges.
All other edges lie in a space of codimension at least the number of
parts minus one. The trace on that orthogonal complement counts only F.
-/

noncomputable section
namespace ThinTrees.Discrepancy

open Finset
open scoped InnerProductSpace

variable {E U V : Type} [Fintype E] [Fintype U] [Fintype V] [DecidableEq E]
  {a : E → U → ℝ} {u : E → V → ℝ} {α δ β : ℝ}

omit [Fintype E] [DecidableEq E] in
lemma projection_directions {F : Finset E} {k : ℕ}
    (hrank : Module.finrank ℝ (Submodule.span ℝ (u '' {e | e ∉ F})) + k ≤ Fintype.card V) :
    ∃ y : Fin k → V → ℝ, (∀ i, y i ⬝ᵥ y i = 1) ∧
      (∀ e, e ∉ F → ∀ i, u e ⬝ᵥ y i = 0) ∧
      (∀ e, ∑ i, (u e ⬝ᵥ y i)^2 ≤ u e ⬝ᵥ u e) := by
  let L := (EuclideanSpace.equiv V ℝ).symm.toLinearEquiv
  let S := Submodule.span ℝ (u '' {e | e ∉ F})
  let T := S.map L.toLinearMap
  have hd : k ≤ Module.finrank ℝ Tᗮ := by
    have ht : Module.finrank ℝ T = Module.finrank ℝ S := L.finrank_map_eq S
    have he := T.finrank_add_finrank_orthogonal
    rw [ht, finrank_euclideanSpace] at he
    exact Nat.le_of_add_le_add_left (hrank.trans he.ge)
  let b := stdOrthonormalBasis ℝ Tᗮ
  let w : Fin k → EuclideanSpace ℝ V := fun i ↦ b (Fin.castLE hd i)
  have hw : Orthonormal ℝ w := by
    have ha := b.orthonormal.comp (Fin.castLE hd) (by intro i j hij; exact Fin.ext (congrArg (Fin.val (n := Module.finrank ℝ Tᗮ)) hij))
    exact (Tᗮ.subtypeₗᵢ.orthonormal_comp_iff).mpr ha
  let y := fun i ↦ (w i).ofLp
  have hi (v : V → ℝ) (i) : ⟪w i, L v⟫_ℝ = v ⬝ᵥ y i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    rfl
  refine ⟨y, fun i ↦ ?_, fun e he i ↦ ?_, fun e ↦ ?_⟩
  · have he := real_inner_self_eq_norm_sq (w i)
    rw [hw.norm_eq_one, one_pow, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at he
    exact he
  · have hm : L (u e) ∈ T :=
      ⟨u e, Submodule.subset_span (Set.mem_image_of_mem _ he), rfl⟩
    rw [← hi]
    exact (T.mem_orthogonal' (w i)).mp (b (Fin.castLE hd i)).property _ hm
  · have he := hw.sum_inner_products_le (s := univ) (L (u e))
    simp only [hi, Real.norm_eq_abs, sq_abs] at he
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at he
    exact he

omit [Fintype E] in
/-- Project to k orthonormal directions and take the trace. -/
lemma projected_trace {plus F : Finset E} {k : ℕ} {c : ℝ}
    (hlo : ∀ y, c * (y ⬝ᵥ y) ≤ ∑ e ∈ plus, (u e ⬝ᵥ y)^2)
    (hlen : ∀ e, u e ⬝ᵥ u e ≤ β)
    (hrank : Module.finrank ℝ (Submodule.span ℝ (u '' {e | e ∉ F})) + k ≤ Fintype.card V) :
    c * k ≤ β * (F ∩ plus).card := by
  obtain ⟨y, hy, hz, hs⟩ := projection_directions hrank
  calc
    _ = ∑ i : Fin k, c * (y i ⬝ᵥ y i) := by simp [hy, mul_comm]
    _ ≤ ∑ i : Fin k, ∑ e ∈ plus, (u e ⬝ᵥ y i)^2 := sum_le_sum fun _ _ ↦ hlo _
    _ = ∑ e ∈ F ∩ plus, ∑ i, (u e ⬝ᵥ y i)^2 := by
      rw [sum_comm]
      symm
      refine sum_subset inter_subset_right ?_
      intro e he he'
      have hne : e ∉ F := fun hf ↦ he' (mem_inter.mpr ⟨hf, he⟩)
      simp [hz e hne]
    _ ≤ ∑ _e ∈ F ∩ plus, β := sum_le_sum fun e _ ↦ (hs e).trans (hlen e)
    _ = _ := by simp [mul_comm]

/-- One sign choice controls every vector in the first block and every
partition test in the other block. Use δ = b⁻² and β = (1 + 1/b)/b. -/
theorem signing (ej : EJ) (hδ : 0 < δ) (hα : 0 ≤ α) (_hβ : 0 ≤ β)
    (ha : ∀ y, ∑ e, (a e ⬝ᵥ y)^2 ≤ y ⬝ᵥ y)
    (hu : ∀ y, ∑ e, (u e ⬝ᵥ y)^2 = y ⬝ᵥ y)
    (hsize : ∀ e, a e ⬝ᵥ a e + u e ⬝ᵥ u e ≤ 2 * α)
    (hlen : ∀ e, u e ⬝ᵥ u e ≤ β)
    (hra : ∀ e i, Frame.Radical (a e i)) (hru : ∀ e i, Frame.Radical (u e i)) :
    ∃ plus : Finset E,
      (∀ y, ∑ e ∈ plus, (a e ⬝ᵥ y)^2 ≤ (∑ e, (a e ⬝ᵥ y)^2)/2 + error α δ * (y ⬝ᵥ y)) ∧
      (∀ F : Finset E, ∀ k : ℕ, Module.finrank ℝ (Submodule.span ℝ (u '' {e | e ∉ F})) + k ≤
        Fintype.card V → (1/2 - error α δ) * k ≤ β * (F ∩ plus).card) := by
  obtain ⟨plus, h1, h2⟩ := two_blocks ej hδ hα ha hu hsize hra hru
  exact ⟨plus, h1, fun _ _ hrank ↦ projected_trace h2 hlen hrank⟩

end ThinTrees.Discrepancy
