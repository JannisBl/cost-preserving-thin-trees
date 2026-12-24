module

public import ThinTrees.SiteCopies

@[expose] public section

/-! # Maintaining the original sites through the tight-set recursion -/

noncomputable section
namespace ThinTrees.Site
open Finset Decomposition

variable {n m d t : ℕ} {G : Graph (n+1) m} {H : Graph d m} {B : Bags n d} {z : EdgeVec m}
  {Y : Finset (Fin d)}

lemma Source.whole_mask (h : Source t G B H z) (S : Finset (Fin m)) (e) :
    ∃ r : ℕ, (t:ℝ) * mask S z e = r := by
  by_cases he : e ∈ S
  · simpa only [mask,ite_eq_left he] using h.whole e
  exact ⟨0,by simp [mask,he]⟩

lemma Source.left (h : Source t G B H z) (desc : SpanningPolytopeDescription)
    (D : Decomposition.Split Y) (hy : Tight H z Y) :
    Source t G (B.left D) (quotient H D.left) (mask (H.inside Y) z) := by
  have hd := hy.2.1
  refine ⟨D.left_feasible desc (by omega) h.poly hy,?_,h.whole_mask _⟩
  intro e he
  have hmem : e ∈ H.inside Y := by by_contra hn; simp [mask,hn] at he
  obtain ⟨ha,hb⟩ := h.compatible e (by simpa [mask,hmem] using he)
  exact ⟨B.left_mem D (Graph.mem_inside.mp hmem).1 ha,B.left_mem D (Graph.mem_inside.mp hmem).2 hb⟩

lemma Source.right (h : Source t G B H z) (desc : SpanningPolytopeDescription)
    (D : Decomposition.Split Y) (hy : Tight H z Y) :
    Source t G (B.right D) (quotient H D.right) (mask (H.inside Y)ᶜ z) := by
  have hd := hy.2.1
  refine ⟨D.right_feasible desc (by omega) h.poly hy,?_,h.whole_mask _⟩
  intro e he
  have hmem : e ∈ (H.inside Y)ᶜ := by by_contra hn; simp only [mask,ite_eq_right hn,lt_self_iff_false] at he
  obtain ⟨ha,hb⟩ := h.compatible e (by simpa only [mask,ite_eq_left hmem] using he)
  exact ⟨B.right_mem D ha,B.right_mem D hb⟩

lemma mask_supported {S : Finset (Fin m)} {T : Finset (Fin m)}
    (h : Extends H (mask S z) (incidence T)) (hx : mask S z ∈ H.poly) : T ⊆ S := by
  intro e he
  by_contra hn
  have hh := H.zero_on_face hx h.in_face e (by simp [mask,hn])
  simp [incidence,he] at hh

lemma Source.join (h : Source t G B H z) (desc : SpanningPolytopeDescription)
    (D : Decomposition.Split Y) (hy : Tight H z Y)
    (L : InitialFamily t G (B.left D) (quotient H D.left) (mask (H.inside Y) z))
    (R : InitialFamily t G (B.right D) (quotient H D.right) (mask (H.inside Y)ᶜ z)) :
    Nonempty (InitialFamily t G B H z) := by
  let := L.fin
  let := R.fin
  let P := Sum.elim L.P R.P
  have hd := hy.2.1
  have hy' := hy.1
  refine ⟨⟨L.Q ⊕ R.Q,inferInstance,P,?_,?_,?_,?_,?_⟩⟩
  · rintro (i|i)
    · exact L.valid i
    exact R.valid i
  · intro _
    rw [Fintype.sum_sum_type]
    change (∑ i, (L.P i).rank) + (∑ i, (R.P i).rank) = d-1
    rw [L.rank, R.rank,card_compl,Fintype.card_fin]
    omega
  · intro _ f
    rw [Fintype.sum_sum_type]
    change (∑ i, (L.P i).balance f) + (∑ i, (R.P i).balance f) = B.balance f
    rw [L.balance, R.balance]
    exact B.split_balance D f
  · intro _ w hw
    rw [Fintype.sum_sum_type]
    refine (add_le_add (L.load w hw) (R.load w hw)).trans ?_
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro e _
    by_cases he : e ∈ H.inside Y <;> simp [mask,he]
  intro _ U hU
  obtain ⟨A,ha,hwa⟩ := L.glue (fun i ↦ U (.inl i)) (fun i ↦ hU (.inl i))
  obtain ⟨C,hc,hwc⟩ := R.glue (fun i ↦ U (.inr i)) (fun i ↦ hU (.inr i))
  have hsa := mask_supported ha (h.left desc D hy).poly
  have hsc := mask_supported hc (h.right desc D hy).poly
  have hdis : Disjoint A C := disjoint_left.mpr fun _ he he' ↦ mem_compl.mp (hsc he') (hsa he)
  refine ⟨A ∪ C,D.glue desc (by omega) (by omega) ha hc hsa hsc,fun w hw ↦ ?_⟩
  rw [sum_union hdis,Fintype.sum_sum_type]
  exact add_le_add (hwa w hw) (hwc w hw)

lemma Source.families (h : Source t G B H z) (desc : SpanningPolytopeDescription) (hd : 2 ≤ d) :
    Nonempty (InitialFamily t G B H z) := by
  induction d using Nat.strong_induction_on generalizing z with
  | ind d ih =>
    by_cases hy : ∃ Y, Tight H z Y
    · obtain ⟨Y,hy⟩ := hy
      have ha := hy.1
      have hb := hy.2.1
      obtain ⟨D⟩ := split_exists (U := Y) (card_pos.mp (by omega))
      have hc : Yᶜ.card+1 < d ∧ 2 ≤ Yᶜ.card+1 := by rw [card_compl,Fintype.card_fin]; omega
      obtain ⟨L⟩ := ih _ hb (h.left desc D hy) ha
      obtain ⟨R⟩ := ih _ hc.1 (h.right desc D hy) hc.2
      exact h.join desc D hy L R
    exact h.terminal desc hd hy

end ThinTrees.Site
