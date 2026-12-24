module

public import ThinTrees.RuntimeBasicOrder
public import ThinTrees.DensePrice

@[expose] public section

/-! # Primal and dual certificates in the supplied order

Both orders are input data. Reindex the feasible region and pull the
primal and the multipliers back along the two inverse permutations. -/

namespace ThinTrees.DenseLP.Binary

variable {I J : Type} [Fintype I] [Fintype J]

theorem ordered_dual (P : Machine) (is : List I) (js : List J)
    (A : Matrix I J ℚ) (b : I → ℚ) (c : J → ℚ)
    (hi : is.Nodup) (hi' : ∀ i, i ∈ is) (hj : js.Nodup) (hj' : ∀ j, j ∈ js)
    (hf : ∃ x, Feasible A b x) (hb : ∃ M : ℝ, ∀ x, Feasible A b x → obj c x ≤ M) :
    ∃ z w, solve P (table is js A b c) = (js.map z,is.map w) ∧
      Feasible A b (cast z) ∧ (∀ i, 0 ≤ w i) ∧ (∀ j, ∑ i, w i * A i j = c j) ∧
      obj c (cast z) = obj b (cast w) := by
  obtain ⟨p,hp⟩ := reorder is hi hi'
  obtain ⟨q,hq⟩ := reorder js hj hj'
  let D := A.submatrix p q
  have htab : table is js A b c = request D (b ∘ p) (c ∘ q) := by
    have hm : vec (fun i => vec (D i)) = is.map (fun i => js.map (A i)) := by
      rw [← hp]
      exact congrArg vec (funext (fun i => hq (A (p i))))
    exact Prod.ext hm.symm (Prod.ext (hp b).symm (hq c).symm)
  have hiff (x : J → ℝ) : Feasible D (b ∘ p) (x ∘ q) ↔ Feasible A b x := by
    change (∀ i, obj (A (p i) ∘ q) (x ∘ q) ≤ (b (p i) : ℝ)) ↔ _
    simp only [obj_perm]
    exact ⟨fun h i => by simpa [obj] using h (p.symm i), fun h i => h (p i)⟩
  obtain ⟨x,hx⟩ := hf
  obtain ⟨M,hM⟩ := hb
  have hmax (u : J → ℝ) (hu : Feasible D (b ∘ p) u) : obj (c ∘ q) u ≤ M := by
    have hu' : (u ∘ q.symm) ∘ q = u := by funext j; simp
    have h := hM _ ((hiff (u ∘ q.symm)).mp (hu'.symm ▸ hu))
    exact (congrArg (obj (c ∘ q)) hu').symm.le.trans ((obj_perm q _ _).le.trans h)
  obtain ⟨hf',hs,hd,he⟩ := P.solver.spec D (b ∘ p) (c ∘ q)
    ⟨_,(hiff x).mpr hx⟩ ⟨M,hmax⟩
  let t := P.solver.run D (b ∘ p) (c ∘ q)
  let z := t.1 ∘ q.symm
  let w := t.2 ∘ p.symm
  have hz : z ∘ q = t.1 := by funext j; simp [z]
  have hw : w ∘ p = t.2 := by funext i; simp [w]
  have hzc : cast z ∘ q = cast t.1 := by rw [← hz]; rfl
  have hwc : cast w ∘ p = cast t.2 := by rw [← hw]; rfl
  refine ⟨z,w,?_,(hiff _).mp (by rw [hzc]; exact hf'),fun i => hs (p.symm i),?_,?_⟩
  · rw [htab,solve_request]
    exact Prod.ext ((congrArg vec hz).symm.trans (hq z)) ((congrArg vec hw).symm.trans (hp w))
  · intro j
    rw [← p.sum_comp (fun i => w i * A i j)]
    simpa [D,w,t] using hd (q.symm j)
  rw [← obj_perm q c, ← obj_perm p b, hzc, hwc]
  exact he

end ThinTrees.DenseLP.Binary
