module

public import ThinTrees.SiteSelect

@[expose] public section

/-! # Quotient records with multiplicity at the start of a halving step

The average of a pack is in the original face. Splitting its tight sets
can further refine that face. All trees of the resulting products are
therefore compatible, and scaling the average by the pack size recovers
exactly the original record multiplicities.
-/

noncomputable section
namespace ThinTrees.Site
open Finset Decomposition

variable {n m d t : ℕ} {G : Graph (n+1) m} {H : Graph d m} {B : Bags n d} {z : EdgeVec m}

structure InitialFamily (t : ℕ) (G : Graph (n+1) m) (B : Bags n d) (H : Graph d m) (z : EdgeVec m) where
  Q : Type
  fin : Fintype Q
  P : Q → Site n m
  valid : ∀ i, (P i).Compatible G ∧ (P i).Sparse t ∧ (P i).Strength t
  rank : let := fin; (∑ i, (P i).rank) = d-1
  balance : let := fin; ∀ f, ∑ i, (P i).balance f = B.balance f
  load : let := fin; ∀ w : EdgeVec m, (∀ i, 0 ≤ w i) →
    ∑ i, (P i).load w ≤ ∑ e, (t * z e) * w e
  glue : let := fin; ∀ U : ∀ i, Finset (Fin (P i).ne), (∀ i, U i ∈ (P i).H.trees) →
    ∃ V, Extends H z (incidence V) ∧ ∀ w : EdgeVec m, (∀ i, 0 ≤ w i) →
      (∑ e ∈ V, w e) ≤ ∑ i, (P i).expense (U i) w

structure Source (t : ℕ) (G : Graph (n+1) m) (B : Bags n d) (H : Graph d m) (z : EdgeVec m) : Prop where
  poly : z ∈ H.poly
  compatible : ∀ e, 0 < z e → G.src e ∈ B.bag (H.src e) ∧ G.dst e ∈ B.bag (H.dst e)
  whole : ∀ e, ∃ r : ℕ, (t:ℝ) * z e = r

lemma Source.proper (h : Source t G B H z) (hd : 0 < d)
    (e) (he : 0 < z e) : H.src e ≠ H.dst e := by
  intro hloop
  have h0 := Graph.poly_rank hd h.poly {H.dst e} (singleton_nonempty _)
  have hm : e ∈ H.inside {H.dst e} := by simp [hloop]
  have hh := (single_le_sum (f := z) (fun i _ ↦ H.nonneg h.poly i) hm).trans h0
  simp at hh
  exact he.not_ge hh

lemma Source.terminal (h : Source t G B H z) (desc : SpanningPolytopeDescription)
    (hd : 2 ≤ d) (hterm : ¬ ∃ Y, Tight H z Y) : Nonempty (InitialFamily t G B H z) := by
  cases d with
  | zero => omega
  | succ d =>
    choose b hb using h.whole
    let E := Σ e, Fin (b e)
    let g := (Fintype.equivFin E).symm
    let tag := fun i ↦ (g i).1
    let J : Graph (d+1) (Fintype.card E) := ⟨H.src ∘ tag,H.dst ∘ tag⟩
    have htag (i) : 0 < z (tag i) := by
      have hpos : 0 < b (tag i) := Nat.zero_lt_of_lt (g i).2.isLt
      have ht : 0 < (t:ℝ) * z (tag i) := by rw [hb]; exact_mod_cast hpos
      exact pos_of_mul_pos_right ht (Nat.cast_nonneg _)
    have heq (w : EdgeVec m) : ∑ i, w (tag i) = ∑ e, (t * z e) * w e := by
      rw [show ∑ i, w (tag i) = ∑ i : E, w i.1 from g.sum_comp (fun i ↦ w i.1),
        Fintype.sum_sigma]
      simp [hb]
    have hstrength : J.StrongOn univ t := by
      intro k p hp
      rw [inter_univ]
      have he := heq (incidence (H.crossing p))
      have he' : ∑ i, incidence (H.crossing p) (tag i) =
          ((J.crossing p).card : ℝ) := by
        simp only [incidence,Graph.mem_crossing,sum_boole]
        rfl
      rw [he',show ∑ e, (t*z e) * incidence (H.crossing p) e =
          (t:ℝ) * ∑ e ∈ H.crossing p, z e by
        conv_rhs => rw [← cost_indicator, cost, mul_sum]
        exact sum_congr rfl fun i _ ↦ by ring] at he
      rw [he]
      exact mul_le_mul_of_nonneg_left (H.partition_poly h.poly p hp) (by positivity)
    obtain ⟨P,hc,hs,hq,hr,hb',hl,hg⟩ := select (G := G) (t := t) B J tag univ hd
      (fun i _ ↦ h.compatible _ (htag i)) (fun i _ ↦ h.proper (by omega) _ (htag i))
      hstrength le_rfl
    refine ⟨⟨Unit,inferInstance,fun _ ↦ P,fun _ ↦ ⟨hc,hs,hq⟩,?_,?_,?_,?_⟩⟩
    · simpa using (show P.rank = d by omega)
    · intro _ f
      simpa using hb' f
    · intro _ w hw
      simpa using (hl w hw).trans (heq w).le
    intro _ U hU
    obtain ⟨A,ha,_,hw⟩ := hg (U ()) (hU ())
    have hcon : H.Connects (A.image tag) := by
      intro s hs
      obtain ⟨i,hi,hcross⟩ := ha.1 s hs
      exact ⟨tag i,mem_image_of_mem tag hi,hcross⟩
    have he : (A.image tag).card = A.card := le_antisymm card_image_le (by
      rw [Frame.tree_card J ha]
      exact Frame.connected_card H hcon)
    have ht := Frame.tree_of_connected H hcon (he.trans (Frame.tree_card J ha))
    refine ⟨A.image tag,terminal_extends desc (by omega) h.poly hterm (H.tree_mem_poly ht) ?_,?_⟩
    · intro e he'
      refine ite_eq_right fun ha ↦ ?_
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      exact (htag i).ne' he'
    intro w hw'
    rw [sum_image (card_image_iff.mp he)]
    simpa using hw w hw'

end ThinTrees.Site
