module

public import ThinTrees.ProductTerminal

@[expose] public section

/-!
# The spanning tree problems defining the face, Section 2.1

Recursively split a proper tight set and its contraction. The two products
use disjoint edge labels. Every gluing has a certificate for the whole
original face, including all tight inequalities not chosen for a split.
-/

noncomputable section
namespace ThinTrees
open Finset

variable {n m : ℕ} {G : Graph n m} {x : EdgeVec m} {U : Finset (Fin n)}

namespace Decomposition

private lemma mask_pos {A : Finset (Fin m)} {e : Fin m} (h : 0 < mask A x e) :
    e ∈ A ∧ 0 < x e := by
  unfold mask at h
  split at h
  · exact ⟨by assumption,h⟩
  · exact (lt_irrefl _ h).elim

lemma Split.join (P : Split U) (desc : SpanningPolytopeDescription)
    (hn : 0 < n) (hu : 0 < U.card)
    (L : Factors (quotient G P.left) (mask (G.inside U) x))
    (R : Factors (quotient G P.right) (mask (G.inside U)ᶜ x)) :
    Nonempty (Factors G x) := by
  let := L.fin
  let := R.fin
  let nv := Sum.elim L.nv R.nv
  let ne := Sum.elim L.ne R.ne
  let H : ∀ i : L.Q ⊕ R.Q, Graph (nv i) (ne i) :=
    fun i ↦ Sum.recOn i (motive := fun j ↦ Graph (nv j) (ne j)) L.H R.H
  let tag : ∀ i : L.Q ⊕ R.Q, Fin (ne i) → Fin m :=
    fun i ↦ Sum.recOn i (motive := fun j ↦ Fin (ne j) → Fin m) L.tag R.tag
  have hdis (i j e f) : L.tag i e ≠ R.tag j f := by
    intro he
    have hl := (mask_pos (L.pos i e)).1
    have hr := (mask_pos (R.pos j f)).1
    exact (mem_compl.mp hr) (he ▸ hl)
  refine ⟨⟨L.Q ⊕ R.Q, inferInstance, nv, ne, H, tag, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro (i|j)
    · exact L.inj i
    · exact R.inj j
  · rintro (i|i) (j|j) e f he
    · exact congrArg Sum.inl (L.sep _ _ _ _ he)
    · exact (hdis i j e f he).elim
    · exact (hdis j i f e he.symm).elim
    · exact congrArg Sum.inr (R.sep _ _ _ _ he)
  · rintro (i|j) e
    · exact (mask_pos (L.pos i e)).2
    · exact (mask_pos (R.pos j e)).2
  · rintro (i|j)
    · have hl := L.poly i
      have he : (fun e ↦ mask (G.inside U) x (L.tag i e)) = fun e ↦ x (L.tag i e) :=
        funext fun e ↦ ite_eq_left (mask_pos (L.pos i e)).1
      rw [he] at hl
      exact hl
    · have hr := R.poly j
      have he : (fun e ↦ mask (G.inside U)ᶜ x (R.tag j e)) = fun e ↦ x (R.tag j e) :=
        funext fun e ↦ ite_eq_left (mask_pos (R.pos j e)).1
      rw [he] at hr
      exact hr
  intro T ht
  obtain ⟨A,ha,hA⟩ := L.glue (fun i ↦ T (.inl i)) (fun i ↦ ht (.inl i))
  obtain ⟨B,hb,hB⟩ := R.glue (fun j ↦ T (.inr j)) (fun j ↦ ht (.inr j))
  have hsa : A ⊆ G.inside U := fun e he ↦ (mask_pos (L.support hA e he)).1
  have hsb : B ⊆ (G.inside U)ᶜ := fun e he ↦ (mask_pos (R.support hB e he)).1
  refine ⟨A ∪ B, P.glue desc hn hu ha hb hsa hsb, fun e he ↦ ?_⟩
  rcases mem_union.mp he with ha' | hb'
  · obtain ⟨i,h⟩ := hA e ha'
    exact ⟨.inl i,h⟩
  obtain ⟨j,h⟩ := hB e hb'
  exact ⟨.inr j,h⟩

lemma factors (desc : SpanningPolytopeDescription) (hn : 0 < n) (hx : x ∈ G.poly) :
    Nonempty (Factors G x) := by
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases h : ∃ W, Tight G x W
    · obtain ⟨W,ht⟩ := h
      have hw := ht.1
      have hwlt := ht.2.1
      obtain ⟨P⟩ := split_exists (U := W) (card_pos.mp (by omega))
      have hr : Wᶜ.card + 1 < n := by rw [card_compl, Fintype.card_fin]; omega
      obtain ⟨L⟩ := ih W.card ht.2.1 (by omega) (P.left_feasible desc hn hx ht)
      obtain ⟨R⟩ := ih (Wᶜ.card + 1) hr (by omega) (P.right_feasible desc hn hx ht)
      exact P.join desc hn (by omega) L R
    exact terminal desc hn hx h

lemma Factors.to_product (P : Factors G x) (desc : SpanningPolytopeDescription) (hn : 0 < n) :
    Nonempty (Product G x) := by
  let := P.fin
  let f := (Fintype.equivFin P.Q).symm
  let label : (Σ i, Fin (P.ne (f i))) ↪ Fin m :=
    ⟨fun e ↦ P.tag (f e.1) e.2, by
      rintro ⟨i,e⟩ ⟨j,g⟩ h
      have he : P.tag (f i) e = P.tag (f j) g := h
      obtain rfl := f.injective (P.sep _ _ _ _ he)
      obtain rfl := P.inj _ he
      rfl⟩
  refine ⟨⟨Fintype.card P.Q, fun i ↦ P.nv (f i), fun i ↦ P.ne (f i),
    fun i ↦ P.H (f i), label, fun i ↦ P.poly (f i), ?_⟩⟩
  intro T ht
  let T' := Equiv.piCongrLeft (fun i ↦ Finset (Fin (P.ne i))) f T
  have he (j) : T' (f j) = T j := by simp [T', Equiv.piCongrLeft_apply_apply]
  have ht' (i) : T' i ∈ (P.H i).trees := by
    obtain ⟨j,rfl⟩ := f.surjective i
    rw [he]
    exact ht j
  obtain ⟨A,hA,hsub⟩ := P.glue T' ht'
  refine ⟨A, ⟨incident_tree desc hn hA.1, hA.in_face⟩, fun e he' ↦ ?_⟩
  obtain ⟨i,g,hg,hg'⟩ := hsub e he'
  obtain ⟨j,rfl⟩ := f.surjective i
  rw [he] at hg
  exact ⟨j,g,hg,hg'⟩

end Decomposition

theorem product_of_rank (desc : SpanningPolytopeDescription) {n m : ℕ}
    (G : Graph (n+1) m) (x : EdgeVec m) (hx : x ∈ G.poly) : Nonempty (Product G x) := by
  obtain ⟨P⟩ := Decomposition.factors desc (Nat.succ_pos n) hx
  exact P.to_product desc (Nat.succ_pos n)

end ThinTrees
