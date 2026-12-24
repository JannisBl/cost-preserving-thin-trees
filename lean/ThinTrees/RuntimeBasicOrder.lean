module

public import ThinTrees.RuntimeBasicData

@[expose] public section

/-! # Running the LP in any given order

The binary optimizer reads the rows and columns in list order. Reindex
the specification, including every real comparison point and every tight
row, so the algorithm never has to construct a classical enumeration. -/

namespace ThinTrees.DenseLP.Binary
open ThinTrees.DenseLP.Active

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

lemma reorder (l : List K) (h : l.Nodup) (hall : ∀ i, i ∈ l) :
    ∃ e : K ≃ K, ∀ {α : Type} (v : K → α), vec (fun i => v (e i)) = l.map v := by
  let f := Equiv.ofBijective l.get
    (show Function.Bijective l.get from
      ⟨fun _ _ he => h.get_inj_iff.mp he, fun i => List.mem_iff_get.mp (hall i)⟩)
  have hn : l.length = Fintype.card K := (Fintype.card_fin _).symm.trans (Fintype.card_congr f)
  let e := ((Fintype.equivFin K).trans (finCongr hn.symm)).trans f
  refine ⟨e,?_⟩
  intro α v
  apply List.ext_getElem (by simp [hn])
  intro i hi hi'
  simp [vec,e,f,Equiv.ofBijective,finCongr]

lemma obj_perm (p : J ≃ J) (c : J → ℚ) (x : J → ℝ) :
    obj (c ∘ p) (x ∘ p) = obj c x := p.sum_comp (fun j => (c j:ℝ) * x j)

theorem ordered_optimal (P : Machine) (is : List I) (js : List J)
    (A : Matrix I J ℚ) (b : I → ℚ) (c : J → ℚ)
    (hi : is.Nodup) (hi' : ∀ i, i ∈ is) (hj : js.Nodup) (hj' : ∀ j, j ∈ js)
    (hf : ∃ x, Feasible A b x) (hn : ∀ x, Feasible A b x → ∀ j, 0 ≤ x j)
    (hc : ∀ j, 0 ≤ c j) :
    ∃ z : J → ℚ, (solve P (table is js A b (-c))).1 = js.map z ∧
      Feasible A b (cast z) ∧ (∀ x, Feasible A b x → obj c (cast z) ≤ obj c x) ∧
      (∀ x, Keeps A b z x → obj c x = obj c (cast z)) := by
  obtain ⟨p,hp⟩ := reorder is hi hi'
  obtain ⟨q,hq⟩ := reorder js hj hj'
  let D := A.submatrix p q
  have htab : table is js A b (-c) = request D (b ∘ p) (-(c ∘ q)) := by
    have hm : vec (fun i => vec (D i)) = is.map (fun i => js.map (A i)) := by
      rw [← hp]
      exact congrArg vec (funext (fun i => hq (A (p i))))
    exact Prod.ext hm.symm (Prod.ext (hp b).symm (hq (-c)).symm)
  have hiff (x : J → ℝ) : Feasible D (b ∘ p) (x ∘ q) ↔ Feasible A b x := by
    change (∀ i, obj (A (p i) ∘ q) (x ∘ q) ≤ (b (p i) : ℝ)) ↔ _
    simp only [obj_perm]
    exact ⟨fun h i => by simpa [obj] using h (p.symm i), fun h i => h (p i)⟩
  have hpos (u : J → ℝ) (hu : Feasible D (b ∘ p) u) (j : J) : 0 ≤ u j := by
    have h := (hiff (u ∘ q.symm)).mp (by rw [show (u ∘ q.symm) ∘ q = u by funext i; simp]; exact hu)
    simpa using hn _ h (q j)
  obtain ⟨x,hx⟩ := hf
  obtain ⟨hw,hm,hk⟩ := optimal D (b ∘ p) (c ∘ q) P.solver
    ⟨_, (hiff x).mpr hx⟩ hpos (fun j => hc (q j))
  let w := (P.solver.run D (b ∘ p) (-(c ∘ q))).1
  let z := w ∘ q.symm
  have hqw : z ∘ q = w := by funext j; simp [z]
  have hcast : cast z ∘ q = cast w := by rw [← hqw]; rfl
  have hv : obj (c ∘ q) (cast w) = obj c (cast z) :=
    (congrArg (obj (c ∘ q)) hcast.symm).trans (obj_perm q _ _)
  refine ⟨z,?_,(hiff _).mp (hcast.symm ▸ (show Feasible D (b ∘ p) (cast w) from hw)),?_,?_⟩
  · rw [htab,solve_request]
    change vec w = _
    exact (congrArg vec hqw).symm.trans (hq z)
  · intro u hu
    exact hv.ge.trans ((hm _ ((hiff u).mpr hu)).trans_eq (obj_perm q c u))
  intro u hu
  refine (obj_perm q c u).symm.trans ((hk (u ∘ q) ?_).trans hv)
  intro i hit
  change obj (A (p i) ∘ q) (cast w) = (b (p i):ℝ) at hit
  rw [← hcast, obj_perm] at hit
  exact (obj_perm q (A (p i)) u).trans (hu (p i) hit)

end ThinTrees.DenseLP.Binary
