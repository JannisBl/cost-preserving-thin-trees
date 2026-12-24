module

public import ThinTrees.CutScale

@[expose] public section
/-! # Marked records on the smaller pure shore -/

noncomputable section
namespace ThinTrees
open Finset
variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}

namespace Site
variable (P : Site n m) (s : Fin (n+1) → Bool)

theorem complement_size (y : Bool) :
    (P.pureSites s (!y))ᶜ.card = (P.pureSites s y).card + (P.omitted s).card := by
  rw [← P.omitted_eq s y, card_compl, card_compl, card_union_of_disjoint (P.apart s y)]
  have h := card_le_univ (P.pureSites s y ∪ P.pureSites s (!y))
  rw [card_union_of_disjoint (P.apart s y)] at h
  omega

def internal (y : Bool) := P.H.inside (P.pureSites s (!y))ᶜ

theorem internal_size (hs : P.Sparse t) (y : Bool) :
    (P.internal s y).card ≤ t * ((P.pureSites s y).card + ((P.omitted s).card - 1)) := by
  refine (hs _).trans ?_
  rw [P.complement_size]
  gcongr; omega

theorem inside_of_whole (hc : P.Compatible G) (y : Bool) (e : Fin P.ne)
    (ha : s (G.src (P.label e)) = y) (hb : s (G.dst (P.label e)) = y) :
    e ∈ P.internal s y := by

    rw [internal, Graph.mem_inside]
    constructor
    · exact mem_compl.mpr fun h => Bool.not_ne_self y
        (((P.mem_pure s).mp h _ (hc e).1).symm.trans ha)
    · exact mem_compl.mpr fun h => Bool.not_ne_self y
        (((P.mem_pure s).mp h _ (hc e).2).symm.trans hb)

end Site

namespace Refined
variable (A : Refined T) {I : Type} [Fintype I]
  {M : Marked.Instance I (Fin A.q) (Fin (n+1))}

theorem whole_size (h : A.pool.Marks M) (s : Fin (n+1) → Bool) (i : Fin A.q) (y : Bool) :
    (M.whole i s y).card ≤ 2 * (A.site i |>.internal s y).card := by
  obtain ⟨r,hc,hd,he⟩ := h
  let P := A.site i
  let E := P.internal s y
  let emb : Fin P.ne ↪ A.pool.Edge := ⟨fun e => ⟨i,e⟩,fun u v h => eq_of_heq (Sigma.mk.inj h).2⟩
  have hmap : Set.MapsTo r ↑(M.whole i s y) ↑(E.map emb) := by
    intro a ha
    obtain ⟨hf, hx,hy⟩ := mem_filter.mp ha
    have hi : (r a).1 = i := (hc a).symm.trans (mem_filter.mp hf).2
    have hor := he a
    change r a ∈ E.map emb
    generalize r a = e at hi hor ⊢
    obtain ⟨j,e⟩ := e
    change j = i at hi
    subst j
    refine mem_map.mpr ⟨e,?_,rfl⟩
    apply P.inside_of_whole s (A.ready i).compat y e
    · rcases hor with h|h
      · exact (congrArg s h.1).symm.trans hx
      · exact (congrArg s h.1).symm.trans hy
    · rcases hor with h|h
      · exact (congrArg s h.2).symm.trans hy
      · exact (congrArg s h.2).symm.trans hx
  rw [card_eq_sum_card_fiberwise hmap]
  calc
    _ ≤ ∑ _e ∈ E.map emb, 2 := sum_le_sum fun e _ =>
      (card_le_card (filter_subset_filter _ (subset_univ _))).trans (hd e)
    _ = _ := by simp [E,P,mul_comm]

theorem minority_of_cut (h : A.pool.Marks M) (hk : 4 * (kappa t : ℝ) * Real.sqrt t ≤ tau t)
    (ht : (tau t : ℝ) ≤ t) (s : Fin (n+1) → Bool) (i : Fin A.q)
    (ok : ∀ y, ¬ (A.site i).Test t (tau t)
      ((A.site i).pureSites s y) ((A.site i).pureSites s (!y))) :
    (kappa t : ℝ) * Real.sqrt (M.minority i s) ≤
      (A.site i).crossings s + 2 * (A.site i).branchCost s t := by
  let P := A.site i
  obtain ⟨y,hy⟩ : ∃ y, (P.pureSites s y).card ≤ (P.pureSites s (!y)).card := by
    rcases le_total (P.pureSites s true).card (P.pureSites s false).card with h|h
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  have hle : M.minority i s ≤ (M.whole i s y).card := by
    cases y
    · exact min_le_right _ _
    · exact min_le_left _ _
  have hu := hle.trans ((A.whole_size h s i y).trans (Nat.mul_le_mul_left 2
    (P.internal_size s (A.ready i).sparse y)))
  have hb := P.cut_bound s y (ok y) hy
  change _ ≤ P.crossings s + 2 * P.branchCost s t
  linarith only [Site.saving_mul hu hk ht,hb,P.branch_lower s t]

theorem minority_bound (stable : ∀ i, (A.site i).Stable t) (h : A.pool.Marks M) (hk : 4 * (kappa t : ℝ) * Real.sqrt t ≤ tau t)
    (ht : (tau t : ℝ) ≤ t) (s : Fin (n+1) → Bool) (i : Fin A.q) :
    (kappa t : ℝ) * Real.sqrt (M.minority i s) ≤
      (A.site i).crossings s + 2 * (A.site i).branchCost s t :=
  A.minority_of_cut h hk ht s i (fun _ => stable i _ _)

end Refined
end ThinTrees
