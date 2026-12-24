module

public import ThinTrees.TreeHalving
public import ThinTrees.FramePrecision

@[expose] public section

/-! # Disjoint blocks for the quotient problems (Section 2.2)

Each quotient has its own edge labels and coordinates. To keep the
inclusion of multisets independent of the numbering of parallel copies
we test that inclusion against every nonnegative weight function. -/

noncomputable section
namespace ThinTrees
open Finset

variable {n m b t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}

structure Bundle {G : Graph (n+1) m} {x : EdgeVec m} {t : ℕ} (T : Pack G x t) (b : ℕ) where
  q : ℕ
  nv : Fin q → ℕ
  ne : Fin q → ℕ
  H : ∀ i, Graph (nv i + 1) (ne i)
  label : (Σ i, Fin (ne i)) → Fin m
  packed : ∀ i, Frame.Packed (H i) b
  subset : ∀ w : EdgeVec m, (∀ i, 0 ≤ w i) →
    (∑ e, w (label e)) ≤ ∑ e, (T.usage e : ℝ) * w e
  glue : ∀ U : ∀ i, Finset (Fin (ne i)), (∀ i, U i ∈ (H i).trees) →
    ∃ W ∈ G.faceBases x, ∀ w : EdgeVec m, (∀ i, 0 ≤ w i) →
      (∑ e ∈ W, w e) ≤ ∑ i, ∑ e ∈ U i, w (label ⟨i,e⟩)

namespace Bundle
variable (Q : Bundle T b)

abbrev Edge := Σ i, Fin (Q.ne i)
abbrev Coord := Σ i, Fin (Q.nv i)

def tagged (i : Fin Q.q) : Fin (Q.ne i) ↪ Q.Edge :=
  ⟨fun e => ⟨i,e⟩, by intro a b h; cases h; rfl⟩

def between (i : Fin Q.q) {k : ℕ} (part : Fin (Q.nv i + 1) → Fin k) :=
  ((Q.H i).crossing part).map (Q.tagged i)

def take (i : Fin Q.q) (v : Q.Coord → ℝ) : Fin (Q.nv i) → ℝ := fun j => v ⟨i,j⟩

def inject (i : Fin Q.q) (v : Fin (Q.nv i) → ℝ) (a : Q.Coord) : ℝ :=
  if h : a.1 = i then v (h ▸ a.2) else 0

theorem dot_inject (i : Fin Q.q) (v : Fin (Q.nv i) → ℝ) (z : Q.Coord → ℝ) :
    Q.inject i v ⬝ᵥ z = v ⬝ᵥ Q.take i z := by
  rw [dotProduct, Fintype.sum_sigma, Finset.sum_eq_single i]
  · simp [inject,take,dotProduct]
  · intro j _ h
    simp [inject,h]
  · simp

theorem take_inject (i : Fin Q.q) (v : Fin (Q.nv i) → ℝ) :
    Q.take i (Q.inject i v) = v := by ext; simp [take,inject]

def proj (i : Fin Q.q) : (Q.Coord → ℝ) →ₗ[ℝ] (Fin (Q.nv i) → ℝ) where
  toFun := Q.take i
  map_smul' _ _ := rfl
  map_add' _ _ := rfl

theorem proj_surjective (i : Fin Q.q) : Function.Surjective (Q.proj i) :=
  fun x => ⟨Q.inject i x, Q.take_inject i x⟩

def extend (u : ∀ i, Fin (Q.ne i) → Fin (Q.nv i) → ℝ) (e : Q.Edge) :=
  Q.inject e.1 (u e.1 e.2)

theorem rank_outside (u : ∀ i, Fin (Q.ne i) → Fin (Q.nv i) → ℝ)
    (h : ∀ i, Frame.InternalRank (Q.H i) (u i))
    (i : Fin Q.q) (k : ℕ) (part : Fin (Q.nv i + 1) → Fin (k+1))
    (hp : Function.Surjective part) :
    Module.finrank ℝ (Submodule.span ℝ (Q.extend u '' {e | e ∉ Q.between i part})) + k
      ≤ Fintype.card Q.Coord := by
  let L := Q.proj i
  let U := Submodule.span ℝ (Q.extend u '' {e | e ∉ Q.between i part})
  let D := Submodule.span ℝ (u i '' {e | part ((Q.H i).src e) = part ((Q.H i).dst e)})
  have hsub : U ≤ D.comap L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨j,e⟩, he, rfl⟩
    change L (Q.inject j (u j e)) ∈ D
    by_cases hji : j = i
    · subst j
      rw [show L (Q.inject i (u i e)) = u i e from Q.take_inject _ _]
      apply Submodule.subset_span
      refine ⟨e,?_,rfl⟩
      by_contra hne
      exact he (Finset.mem_map.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne⟩,rfl⟩)
    · have hz : L (Q.inject j (u j e)) = 0 := by
        change Q.take i (Q.inject j (u j e)) = 0
        ext a
        simp [take,inject,Ne.symm hji]
      rw [hz]
      exact D.zero_mem
  have ha := (L.domRestrict U).finrank_range_add_finrank_ker
  have h1 : LinearMap.range (L.domRestrict U) ≤ D := by
    rintro _ ⟨v,rfl⟩
    exact hsub v.property
  have hr := Submodule.finrank_mono h1
  have h2 : (LinearMap.ker (L.domRestrict U)).map U.subtype ≤ LinearMap.ker L := by
    rintro _ ⟨v,hv,rfl⟩
    exact hv
  have hr' := Submodule.finrank_mono h2
  rw [Submodule.finrank_map_subtype_eq] at hr'
  have hb := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (Q.proj_surjective i),finrank_top,
    Module.finrank_pi, Fintype.card_fin, Module.finrank_pi] at hb
  have hc : Module.finrank ℝ D ≤ Q.nv i + 1 - (k+1) := h i _ part hp
  have hk : k+1 ≤ Q.nv i + 1 := by simpa using Fintype.card_le_of_surjective part hp
  change Module.finrank ℝ U + k ≤ _
  omega

/-- Zero extension preserves the common norm bound. Projection onto one
block suffices for the internal-edge dimension bound for that quotient. -/
theorem frames (hb : 1 ≤ b) :
    ∃ u : Q.Edge → Q.Coord → ℝ,
      (∀ e i, Frame.Radical (u e i)) ∧
      (∀ y, ∑ e, (u e ⬝ᵥ y)^2 = y ⬝ᵥ y) ∧
      (∀ e, u e ⬝ᵥ u e ≤ Frame.threshold b) ∧
      ∀ i k (part : Fin (Q.nv i + 1) → Fin (k+1)), Function.Surjective part →
        Module.finrank ℝ (Submodule.span ℝ (u '' {e | e ∉ Q.between i part})) + k
          ≤ Fintype.card Q.Coord := by
  choose v hv hn hr hrad _ using fun i => Frame.frame_precision (Q.packed i) hb
  refine ⟨Q.extend v,?_,?_,?_,Q.rank_outside v hr⟩
  · intro e i
    unfold extend inject
    split
    · exact hrad _ _ _
    · exact Frame.Radical.zero
  · intro y
    rw [Fintype.sum_sigma]
    simp only [extend,dot_inject]
    simp_rw [fun i => Frame.eval_identity (hv i) (Q.take i y)]
    rw [dotProduct, Fintype.sum_sigma]
    rfl
  · rintro ⟨i,e⟩
    simp only [extend,dot_inject,take_inject]
    exact hn i e


def selected (plus : Finset Q.Edge) (i : Fin Q.q) : Finset (Fin (Q.ne i)) :=
  univ.filter fun e => (⟨i,e⟩ : Q.Edge) ∈ plus

theorem between_count (plus : Finset Q.Edge) (i : Fin Q.q) {k : ℕ}
    (part : Fin (Q.nv i + 1) → Fin k) :
    (Q.between i part ∩ plus).card =
      ∑ e ∈ (Q.H i).crossing part, mark (Q.selected plus i) e := by
  rw [sum_mark, show Q.between i part ∩ plus =
    (Q.selected plus i ∩ (Q.H i).crossing part).map (Q.tagged i) by
      ext e
      simp only [between,mem_inter,mem_map,selected,mem_filter,mem_univ,true_and]
      constructor
      · rintro ⟨⟨f,hf,rfl⟩,h⟩
        exact ⟨f,⟨h,hf⟩,rfl⟩
      · rintro ⟨f,⟨h,hf⟩,rfl⟩
        exact ⟨⟨f,hf,rfl⟩,h⟩, card_map]

def cutWeight (G : Graph (n+1) m) (s : Fin (n+1) → Bool) : EdgeVec m :=
  incidence (G.cut s)

theorem combine (nw : TreePackingTheorem) (plus : Finset Q.Edge) (r : ℕ)
    (h : ∀ i k (part : Fin (Q.nv i + 1) → Fin (k+1)), Function.Surjective part →
      r * k ≤ (Q.between i part ∩ plus).card) :
    ∃ U : Pack G x r, ∀ s, U.load s ≤ ∑ e ∈ plus, cutWeight G s (Q.label e) := by
  have hp (i : Fin Q.q) (k : ℕ) (part : Fin (Q.nv i + 1) → Fin (k+1))
      (hs : Function.Surjective part) :
      r * k ≤ ∑ e ∈ (Q.H i).crossing part, mark (Q.selected plus i) e := by
    rw [← Q.between_count]
    exact h i k part hs
  choose V hv hcap using fun i => nw (Q.H i) _ r (hp i)
  choose W hw hsub using fun j => Q.glue (fun i => V i j) (fun i => hv i j)
  let U : Pack G x r := fun i => ⟨W i,hw i⟩
  refine ⟨U,fun s => ?_⟩
  let w := cutWeight G s
  have hw0 (e) : 0 ≤ w e := by simp [w,cutWeight,incidence]; split <;> norm_num
  have hw₁ (j) : mass G s (incidence (U j).val) = ∑ e ∈ W j, w e := by
    change (∑ i ∈ G.cut s, incidence (W j) i) = ∑ i ∈ W j, incidence (G.cut s) i
    rw [incidence_sum, incidence_sum, inter_comm]
  have he (i : Fin Q.q) (j : Fin r) :
      (∑ e ∈ V i j, w (Q.label ⟨i,e⟩)) =
        ∑ e, (mark (V i j) e : ℝ) * w (Q.label ⟨i,e⟩) := by
    simp [mark]
  rw [U.load_eq]
  simp_rw [hw₁]
  refine (Finset.sum_le_sum (fun j _ => hsub j w hw0)).trans ?_
  rw [show (∑ e ∈ plus, cutWeight G s (Q.label e)) =
      ∑ e : Q.Edge, if e ∈ plus then w (Q.label e) else 0 by simp [w],
    Fintype.sum_sigma, Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro e _
  rw [← Finset.sum_mul, ← Nat.cast_sum]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcap i e)) (hw0 _)).trans ?_
  simp [mark, selected, ite_mul]

end Bundle
end ThinTrees
