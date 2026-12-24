module

public import ThinTrees.SiteForestUnion
public import ThinTrees.SiteSelect

@[expose] public section

/-! # Renumbering the retained edges of a sparse quotient -/

namespace ThinTrees.Site.DenseSearch
open Finset PackingAlgorithm

variable {n m d t a K : ℕ} {G : Graph (n+1) m}

noncomputable def Price.level (p : Price) := (p.num:ℝ)/p.den

theorem Tracks.level {r : ℕ} {p : Price} {q : ℝ} (h : Tracks p n t r q) : p.level = q := by
  rw [Price.level,← h.eq,mul_comm,mul_div_cancel_right₀ q (by exact_mod_cast h.pos.ne')]

structure Selection (G : Graph (n+1) m) (t : ℕ) (p : Price) (B : Bags n d)
    (H : Graph d a) (tag : Fin a → Fin m) (S : Finset (Fin a)) (K : ℕ) where
  site : Site n m
  calls : ℕ
  compat : site.Compatible G
  sparse : site.Sparse t
  strength : site.Strength p.level
  realizes : site.Realizes B H tag S
  limit : calls ≤ Partial.quota a t K

def select (o : Optimizer a t 1 K) (p : Price) (B : Bags n d) (H : Graph d a)
    (tag : Fin a → Fin m) (S : Finset (Fin a)) (hd : 2 ≤ d)
    (hc : ∀ e ∈ S, G.src (tag e) ∈ B.bag (H.src e) ∧ G.dst (tag e) ∈ B.bag (H.dst e))
    (hp : ∀ e ∈ S, H.src e ≠ H.dst e)
    (hs : H.StrongOn S p.level) (hr : Tracks p n t (d-1) p.level) (hq : 0 < p.level) :
    Selection G t p B H tag S K := by
  cases d with
  | zero => omega
  | succ d =>
    let out := Partial.keep o H p.ceil S
    let A := out.1
    let l := (A.orderEmbOfFin rfl).toEmbedding
    have hl (e) : l e ∈ A := A.orderEmbOfFin_mem rfl e
    have spec := sparse o hr hq hs
    have hsub (e) : l e ∈ S := spec.1 (hl e)
    have himg : univ.map l = A := by
      ext e
      constructor
      · intro he
        obtain ⟨i,_,rfl⟩ := mem_map.mp he
        exact hl _
      intro he
      change e ∈ (A : Set (Fin a)) at he
      rw [← A.range_orderEmbOfFin rfl] at he
      obtain ⟨i,hi⟩ := he
      exact mem_map.mpr ⟨i,mem_univ _,hi⟩
    let Q : Site n m := ⟨d, A.card, H.restrict l, tag ∘ l, B.bag, by omega, B.nonempty, B.disjoint,
      fun e ↦ hp _ (hsub e)⟩
    refine ⟨Q,out.2,fun e ↦ hc _ (hsub e),?_,?_,⟨rfl,fun _ ↦ rfl,?_,?_⟩,spec.2.2.2⟩
    · intro Y
      apply le_trans _ (spec.2.2.1 Y)
      rw [← card_map l]
      exact card_le_card (by
        intro e he
        obtain ⟨i,hi,rfl⟩ := mem_map.mp he
        have hi' := Graph.mem_inside.mp hi
        exact mem_inter.mpr ⟨Graph.mem_inside.mpr hi',hl _⟩)
    · intro k p hsur
      refine (spec.2.1 k p hsur).trans ?_
      apply Nat.cast_le.mpr
      rw [← card_map l (s := Q.H.crossing p)]
      apply card_le_card
      intro e he
      obtain ⟨he,he'⟩ := mem_inter.mp he
      change e ∈ A at he'
      rw [← himg] at he'
      obtain ⟨i,_,rfl⟩ := mem_map.mp he'
      have he' := Graph.mem_crossing.mp he
      exact mem_map.mpr ⟨i, Graph.mem_crossing.mpr he', rfl⟩
    · intro w hw
      change ∑ e, w (tag (l e)) ≤ _
      rw [← sum_map univ l (fun i ↦ w (tag i)), himg]
      exact sum_le_sum_of_subset_of_nonneg spec.1 (fun _ _ _ ↦ hw _)
    · intro T hT
      refine ⟨T.map l, (H.tree_restrict l T).mp hT, ?_, ?_⟩
      · intro e he
        obtain ⟨i,_,rfl⟩ := mem_map.mp he
        exact hsub _
      intro w _
      rw [sum_map]
      exact le_rfl

end ThinTrees.Site.DenseSearch
