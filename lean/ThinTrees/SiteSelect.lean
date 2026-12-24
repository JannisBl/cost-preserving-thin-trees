module

public import ThinTrees.SiteSparse
public import ThinTrees.SiteBags

@[expose] public section

/-! # Restricting records to a sparse set of sufficient strength -/

noncomputable section
namespace ThinTrees.Site
open Finset

variable {n m d t a : ℕ} {G : Graph (n+1) m} {q : ℝ}

def Realizes (Q : Site n m) (B : Bags n d) (H : Graph d a) (tag : Fin a → Fin m)
    (S : Finset (Fin a)) : Prop :=
  Q.rank+1 = d ∧ (∀ f, Q.balance f = B.balance f) ∧
    (∀ w : EdgeVec m, (∀ i, 0 ≤ w i) → Q.load w ≤ ∑ e ∈ S, w (tag e)) ∧
    ∀ A ∈ Q.H.trees, ∃ C ∈ H.trees, C ⊆ S ∧
      ∀ w : EdgeVec m, (∀ i, 0 ≤ w i) → (∑ e ∈ C, w (tag e)) ≤ Q.expense A w

theorem select (B : Bags n d) (H : Graph d a) (tag : Fin a → Fin m)
    (S : Finset (Fin a)) (hd : 2 ≤ d)
    (hc : ∀ e ∈ S, G.src (tag e) ∈ B.bag (H.src e) ∧ G.dst (tag e) ∈ B.bag (H.dst e))
    (hp : ∀ e ∈ S, H.src e ≠ H.dst e)
    (hs : H.StrongOn S q) (hq : q ≤ t) :
    ∃ Q : Site n m, Q.Compatible G ∧ Q.Sparse t ∧ Q.Strength q ∧ Q.Realizes B H tag S := by
  cases d with
  | zero => omega
  | succ d =>
    obtain ⟨A,hA,ha,hsparse⟩ := hs.sparse hq
    let l : Fin A.card ↪ Fin a :=
      A.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
    have hl (e) : l e ∈ A := (A.equivFin.symm e).property
    have hsub (e) : l e ∈ S := hA (hl e)
    have himg : univ.map l = A := by
      ext e
      constructor
      · intro he
        obtain ⟨i,_,rfl⟩ := mem_map.mp he
        exact hl _
      intro he
      obtain ⟨i,hi⟩ := A.equivFin.symm.surjective ⟨e,he⟩
      exact mem_map.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩
    let Q : Site n m := ⟨d, A.card, H.restrict l, tag ∘ l, B.bag, by omega, B.nonempty, B.disjoint,
      fun e ↦ hp _ (hsub e)⟩
    refine ⟨Q,fun e ↦ hc _ (hsub e),?_,?_,rfl,fun _ ↦ rfl,?_,?_⟩
    · intro Y
      apply le_trans _ (hsparse Y)
      rw [← card_map l]
      exact card_le_card (by
        intro e he
        obtain ⟨i,hi,rfl⟩ := mem_map.mp he
        have hi' := Graph.mem_inside.mp hi
        exact mem_inter.mpr ⟨Graph.mem_inside.mpr hi',hl _⟩)
    · intro k p hsur
      refine (ha k p hsur).trans ?_
      apply Nat.cast_le.mpr
      rw [← card_map l (s := Q.H.crossing p)]
      apply card_le_card
      intro e he
      obtain ⟨he,he'⟩ := mem_inter.mp he
      rw [← himg] at he'
      obtain ⟨i,_,rfl⟩ := mem_map.mp he'
      have he' := Graph.mem_crossing.mp he
      exact mem_map.mpr ⟨i, Graph.mem_crossing.mpr he', rfl⟩
    · intro w hw
      change ∑ e, w (tag (l e)) ≤ _
      rw [← sum_map univ l (fun i ↦ w (tag i)), himg]
      exact sum_le_sum_of_subset_of_nonneg hA (fun _ _ _ ↦ hw _)
    · intro T hT
      refine ⟨T.map l, (H.tree_restrict l T).mp hT, ?_, ?_⟩
      · intro e he
        obtain ⟨i,_,rfl⟩ := mem_map.mp he
        exact hsub _
      intro w _
      rw [sum_map]
      exact le_rfl

end ThinTrees.Site
