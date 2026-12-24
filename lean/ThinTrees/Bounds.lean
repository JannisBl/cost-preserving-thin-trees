module

public import ThinTrees.Faces
public import ThinTrees.RankBounds

@[expose] public section

noncomputable section
namespace ThinTrees

variable {n m : ℕ} {x : EdgeVec m}

def mass (G : Graph n m) (s : Fin n → Bool) (y : EdgeVec m) : ℝ :=
  ∑ e ∈ G.cut s, y e

theorem mass_nonneg (G : Graph n m) (s : Fin n → Bool) {y : EdgeVec m}
    (hy : ∀ e, 0 ≤ y e) : 0 ≤ mass G s y :=
  Finset.sum_nonneg (fun i _ => hy i)

theorem grid_nonneg {k : ℕ} {y : EdgeVec m} (hk : 0 < k) (hy : OnGrid k y)
    (e : Fin m) : 0 ≤ y e := by
  obtain ⟨a, ha⟩ := hy e
  have hn : 0 ≤ (k : ℝ) * y e := by rw [ha]; positivity
  by_contra! hneg
  have hpos : 0 < (k : ℝ) := by exact_mod_cast hk
  exact (mul_neg_of_pos_of_neg hpos hneg).not_ge hn

theorem cost_indicator (A : Finset (Fin m)) (y : EdgeVec m) :
    cost (incidence A) y = ∑ e ∈ A, y e := by
  simp only [cost, incidence, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter, show Finset.univ.filter (fun e => e ∈ A) = A by ext; simp]

/-- Every nontrivial cut has mass at least one in the spanning tree polytope. -/
theorem Graph.cut_lower (G : Graph n m) (hx : x ∈ G.poly) (s : Fin n → Bool)
    (hs : NontrivialCut s) : 1 ≤ ∑ e ∈ G.cut s, x e := by
  let l := costMap (incidence (G.cut s))
  have hsub : incidence '' G.trees ⊆ l ⁻¹' Set.Ici 1 := by
    rintro _ ⟨T, hT, rfl⟩
    obtain ⟨e, he, hcross⟩ := hT.1 s hs
    have hmem : e ∈ G.cut s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcross⟩
    change 1 ≤ cost (incidence (G.cut s)) (incidence T)
    rw [cost_indicator]
    have hle : incidence T e ≤ ∑ i ∈ G.cut s, incidence T i :=
      Finset.single_le_sum (fun i _ => G.nonneg (G.tree_mem_poly hT) i) hmem
    simpa only [incidence, ite_eq_left he] using hle
  have hconv := (convex_Ici (𝕜 := ℝ) (1 : ℝ)).linear_preimage l
  rw [← cost_indicator]
  exact convexHull_min hsub hconv hx

end ThinTrees
