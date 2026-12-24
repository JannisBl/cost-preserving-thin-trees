module

public import ThinTrees.SiteTest
public import ThinTrees.SiteSelect

@[expose] public section

/-! # One step of the laminar refinement, Section 2.3 -/

noncomputable section
namespace ThinTrees.Site
open Finset Decomposition

variable {n m t : ℕ} {G : Graph (n+1) m} {P : Site n m} {q τ : ℝ}
    {U W Y : Finset (Fin (P.rank+1))}

lemma left_strong (D : Decomposition.Split Y)
    (hd : q * ((Y.card : ℝ) - 1) ≤ ((P.H.inside Y).card : ℝ))
    (hmin : ∀ Z : Finset (Fin (P.rank+1)), Z ⊂ Y → Z.Nonempty →
        ((P.H.inside Z).card:ℝ) ≤ q * ((Z.card:ℝ) - 1)) :
    (quotient P.H D.left).StrongOn (P.H.inside Y) q := by
  intro k p hp
  by_cases hk : k = 0
  · simp [hk]
  let r := p ∘ D.left
  have hi : Y.image r = univ := by
    ext i
    simp only [mem_univ, iff_true, mem_image]
    obtain ⟨v,rfl⟩ := hp i
    obtain ⟨u,hu,he⟩ := D.left_onto v
    exact ⟨u,hu,congrArg p he⟩
  have hi' : (Y.image r).card = k + 1 := by simp [hi]
  have hh := Graph.dense_cross (S := univ) (Y := Y) (q := q) (H := P.H) r
    (by omega) (by simpa using hd) (by simpa using hmin)
  simp only [hi',Nat.cast_add,Nat.cast_one,add_sub_cancel_right,inter_univ] at hh
  rw [inter_comm]
  exact hh

lemma right_strong (D : Decomposition.Split Y) (hs : P.Strength q) :
    (quotient P.H D.right).StrongOn (P.H.inside Y)ᶜ q := by
  intro k p hp
  refine (hs _ _ (hp.comp D.right_onto)).trans ?_
  apply Nat.cast_le.mpr
  apply card_le_card
  intro e he
  refine mem_inter.mpr ⟨he,mem_compl.mpr fun h ↦ ?_⟩
  obtain ⟨ha,hb⟩ := Graph.mem_inside.mp h
  exact Graph.mem_crossing.mp he (congrArg p (((D.right_zero _).mpr ha).trans
    ((D.right_zero _).mpr hb).symm))

lemma right_proper (D : Decomposition.Split Y) (e : Fin P.ne)
    (he : e ∈ (P.H.inside Y)ᶜ) :
    (quotient P.H D.right).src e ≠ (quotient P.H D.right).dst e := by
  intro h
  change D.right (P.H.src e) = D.right (P.H.dst e) at h
  have hiff : P.H.src e ∈ Y ↔ P.H.dst e ∈ Y := by rw [← D.right_zero, ← D.right_zero,h]
  by_cases ha : P.H.src e ∈ Y
  · exact mem_compl.mp he (Graph.mem_inside.mpr ⟨ha,hiff.mp ha⟩)
  exact P.proper e (D.right_inj (mem_compl.mpr ha) (mem_compl.mpr (mt hiff.mpr ha)) h)

lemma realizes_split (nw : TreePackingTheorem) (hy : 2 ≤ Y.card)
    (D : Decomposition.Split Y) {L R : Site n m}
    (hL : L.Realizes (P.bags.left D) (quotient P.H D.left) P.label (P.H.inside Y))
    (hR : R.Realizes (P.bags.right D) (quotient P.H D.right) P.label (P.H.inside Y)ᶜ) :
    P.Split L R := by
  obtain ⟨hl,hbl,hsl,htl⟩ := hL
  obtain ⟨hr,hbr,hsr,htr⟩ := hR
  constructor
  · have : Y.card + Yᶜ.card = P.rank + 1 := by simp
    omega
  · intro f
    rw [hbl,hbr]
    exact P.bags.split_balance D f
  · intro w hw
    refine (add_le_add (hsl w hw) (hsr w hw)).trans ?_
    rw [sum_add_sum_compl]
    exact le_rfl
  intro A ha B hb
  obtain ⟨A',ha',hsa,hwa⟩ := htl A ha
  obtain ⟨B',hb',hsb,hwb⟩ := htr B hb
  have hd : Disjoint A' B' :=
    disjoint_left.mpr fun _ he he' ↦ mem_compl.mp (hsb he') (hsa he)
  have he : incidence (A' ∪ B') = incidence A' + incidence B' := by
    ext e
    by_cases h : e ∈ A'
    · simp [incidence,h,disjoint_left.mp hd h]
    simp [incidence,h]
  refine ⟨A' ∪ B',incident_tree (rank_of_packing nw) (by omega) ?_,?_⟩
  · rw [he]
    exact D.combine (rank_of_packing nw) (by omega) (by omega)
      ((quotient P.H D.left).tree_mem_poly ha') ((quotient P.H D.right).tree_mem_poly hb')
      (fun e he ↦ ite_eq_right (mt (@hsa e) he))
  intro w hw
  rw [expense,sum_union hd]
  exact add_le_add (hwa w hw) (hwb w hw)

theorem split (nw : TreePackingTheorem)
    (hc : P.Compatible G) (hs : P.Strength q) (ht : P.Test t τ U W)
    (hl : τ < q) (hu : q ≤ t) (hn : 0 ≤ τ) (hm : τ ≤ t/4) :
    ∃ L R : Site n m, P.Split L R ∧ L.Compatible G ∧ R.Compatible G ∧
      L.Sparse t ∧ R.Sparse t ∧ L.Strength (q - splitLoss τ U.card) ∧
      R.Strength q ∧ L.rank ≤ 2 * U.card ∧ 10 * L.rank ≤ 7 * P.rank := by
  obtain ⟨Y,hy,hp,hr,hr',hd,hmin⟩ := ht.choose hs hl hu hn hm
  obtain ⟨D⟩ := split_exists (U := Y) (card_pos.mp (by omega))
  have hy' : 2 ≤ Yᶜ.card+1 := by rw [card_compl,Fintype.card_fin]; omega
  have hq : q - splitLoss τ U.card ≤ t := (sub_le_self _ (by unfold splitLoss; positivity)).trans hu
  obtain ⟨L,hcl,hsl,hql,hL⟩ := select (G := G) (P.bags.left D) (quotient P.H D.left)
    P.label (P.H.inside Y) hy
    (fun e he ↦ ⟨P.bags.left_mem D (Graph.mem_inside.mp he).1 (hc e).1,
      P.bags.left_mem D (Graph.mem_inside.mp he).2 (hc e).2⟩)
    (fun e he heq ↦ P.proper e (D.left_inj (Graph.mem_inside.mp he).1
      (Graph.mem_inside.mp he).2 heq)) (left_strong D hd hmin) hq
  obtain ⟨R,hcr,hsr,hqr,hR⟩ := select (G := G) (P.bags.right D) (quotient P.H D.right)
    P.label (P.H.inside Y)ᶜ hy'
    (fun e _ ↦ ⟨P.bags.right_mem D (hc e).1,P.bags.right_mem D (hc e).2⟩)
    (right_proper D) (right_strong D hs) hu
  have := hL.1
  exact ⟨L,R,realizes_split nw hy D hL hR,hcl,hcr,hsl,hsr,hql,hqr,by omega,by omega⟩

end ThinTrees.Site
