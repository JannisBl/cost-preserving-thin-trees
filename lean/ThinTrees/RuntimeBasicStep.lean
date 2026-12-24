module

public import ThinTrees.RuntimeBasicOrder

@[expose] public section

/-! # Active rows in the binary LP

Each computed dot product and row sign is the one in the active-face
test. The second row block follows the order of the first one. -/

namespace ThinTrees.DenseLP.Binary
open ThinTrees.DenseLP.Active Matrix

variable {I J : Type} [Fintype I] [Fintype J]
variable (is : List I) (js : List J) (A : Matrix I J ℚ) (b : I → ℚ) (c : J → ℚ)

omit [Fintype I] in
theorem flags_table (z : J → ℚ) (hj : js.Nodup) (hall : ∀ j, j ∈ js) :
    flags (table is js A b c) (js.map z) =
      is.map (fun i => decide ((A *ᵥ z) i = b i)) := by
  classical
  have h : js.toFinset = Finset.univ := by ext; simp [hall]
  simp only [table, flags, List.zip_map', List.map_map, Function.comp_def,
    RuntimeEllipsoid.dot, ← List.sum_toFinset _ hj, h]
  rfl

def doubled (l : List I) : List (I ⊕ I) := l.map Sum.inl ++ l.map Sum.inr

omit [Fintype I] in
theorem double_nodup (hi : is.Nodup) : (doubled is).Nodup := by
  refine List.nodup_append.mpr ⟨hi.map Sum.inl_injective,hi.map Sum.inr_injective,?_⟩
  intro a ha d hd
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hd
  simp

omit [Fintype I] in
theorem double_all (hi : ∀ i, i ∈ is) (r : I ⊕ I) : r ∈ doubled is := by
  cases r <;> simp [doubled, hi]

variable [DecidableEq J]

omit [Fintype I] [Fintype J] in
theorem costs_eq (hj : js.Nodup) :
    costs js.length = js.map (fun j => js.map (-coord j)) := by
  apply List.ext_getElem (by simp [costs])
  intro i _ hi
  simp only [costs, List.getElem_map, List.getElem_range]
  apply List.ext_getElem (by simp)
  intro k _ hk
  simp only [List.getElem_map, List.getElem_range,Pi.neg_apply,coord,hj.getElem_inj_iff]
  split <;> simp

omit [Fintype I] in
theorem augmented_table (z : J → ℚ) (j : J) (hj : js.Nodup) (hall : ∀ j, j ∈ js) :
    augmented (table is js A b c) (flags (table is js A b c) (js.map z)) (js.map (-coord j)) =
      table (doubled is) js (extend A b z) (right A b z) (-coord j) := by
  rw [flags_table is js A b c z hj hall]
  simp only [augmented,table,doubled,List.zip_map', List.map_append,List.map_map,
    Function.comp_def,decide_eq_true_eq,extra,right,Sum.elim_inl,Sum.elim_inr]
  congr 3
  funext i
  split <;> simp [negate,Function.comp_def]

theorem next_spec (P : Machine) (z : J → ℚ) (j : J)
    (hi : is.Nodup) (hi' : ∀ i, i ∈ is) (hj : js.Nodup) (hj' : ∀ k, k ∈ js)
    (hz : Feasible A b (cast z)) (hn : ∀ x, Feasible A b x → ∀ k, 0 ≤ x k) :
    ∃ w : J → ℚ,
      refinePoint P (table is js A b c) (js.map z) (js.map (-coord j)) = js.map w ∧
      Feasible A b (cast w) ∧ Keeps A b z (cast w) ∧
      ∀ x, Keeps A b w x → x j = cast w j := by
  obtain ⟨w,he,hw,_,hfix⟩ := ordered_optimal P (doubled is) js (extend A b z)
    (right A b z) (coord j) (double_nodup is hi) (double_all is hi') hj hj'
    ⟨cast z,(extended A b z _).mpr ⟨hz,fun _ => id⟩⟩
    (fun x hx => hn x ((extended A b z _).mp hx).1)
    (by intro i; unfold coord; split <;> norm_num)
  obtain ⟨hf,hk⟩ := (extended A b z _).mp hw
  refine ⟨w,?_,hf,hk,fun x hx => by simpa only [coord_obj] using hfix x (lifted A b z _ x hx)⟩
  rw [refinePoint,augmented_table is js A b c z j hj hj']
  exact he

end ThinTrees.DenseLP.Binary
