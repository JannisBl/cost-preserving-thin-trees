module

public import ThinTrees.SiteUnion
public import ThinTrees.ComponentRank
public import ThinTrees.SiteDensity

@[expose] public section

/-! # Maximum unions of forests retain fractional strength, Section 2.1

For the union-rank minimizer U, every link outside U is kept and each
forest spans the components of U. For any partition with internal link
set I, contraction is measured by rank(U ∪ I). Its rank deficit is
paid by the original strength. The other parts are paid by crossings
inside U, using b ≥ q. This verifies the projection and combination
of the two packings directly on every partition.
-/

noncomputable section
namespace ThinTrees.Graph.StrongOn
open Finset UnionRank

variable {n m b : ℕ} {H : Graph (n+1) m} {S A U : Finset (Fin m)} {q : ℝ}

lemma trees_nonempty (hs : H.StrongOn S q) (hq : 0 < q) : H.trees.Nonempty := by
  apply tree_exists
  intro s hboth
  obtain ⟨i,j,hij⟩ := hboth
  let p := fun v ↦ if s v then (1:Fin 2) else 0
  have hp : Function.Surjective p := by
    have hx : (s i = false ∧ s j = true) ∨ (s j = false ∧ s i = true) := by
      revert hij
      cases s i <;> cases s j <;> decide
    intro k
    rcases hx with ⟨hi,hj⟩ | ⟨hj,hi⟩
    · fin_cases k
      · exact ⟨i,by simp [p,hi]⟩
      exact ⟨j,by simp [p,hj]⟩
    fin_cases k
    · exact ⟨j,by simp [p,hj]⟩
    exact ⟨i,by simp [p,hi]⟩
  have hh : (0:ℝ) < (H.crossing p ∩ S).card := (by simpa using hq : 0 < q * ((1:ℕ):ℝ)).trans_le
    (hs 1 p hp)
  obtain ⟨e,he⟩ := card_pos.mp (Nat.cast_pos.mp hh)
  exact ⟨e,mem_univ _,fun h ↦ Graph.mem_crossing.mp (mem_inter.mp he).1 (by simp [p,h])⟩

lemma projected (hs : H.StrongOn S q) (hb : H.trees.Nonempty)
    (F : Finset (Fin m)) :
    q * n ≤ q * baseRank H.trees F + ((S \ F).card:ℝ) := by
  obtain ⟨k,p,hp,hsub,hr⟩ := component_partition hb F
  have hle : (H.crossing p ∩ S).card ≤ (S \ F).card := by
    refine card_le_card fun e he ↦ ?_
    obtain ⟨he,he'⟩ := mem_inter.mp he
    exact mem_sdiff.mpr ⟨he',mem_compl.mp (hsub he)⟩
  have h : q * k ≤ ((S \ F).card:ℝ) := (hs k p hp).trans (Nat.cast_le.mpr hle)
  conv_lhs => rw [← hr,Nat.cast_add,mul_add]
  exact add_le_add le_rfl h

lemma saturated (hA : A ⊆ S) (hu : UnionOf H.trees b A)
    (he : A.card = b * baseRank H.trees U + (S \ U).card) :
    A \ U = S \ U ∧ (A ∩ U).card = b * baseRank H.trees U := by
  have h₁ := hu.rank U
  have hs := sdiff_subset_sdiff hA (Subset.refl U)
  have h₂ := card_le_card hs
  have h₃ := card_inter_add_card_sdiff A U
  exact ⟨eq_of_subset_of_card_le hs (by omega),by omega⟩

lemma internal_rank (hb : H.trees.Nonempty) {k : ℕ}
    (p : Fin (n+1) → Fin (k+1)) (hp : Function.Surjective p) :
    baseRank H.trees (H.crossing p)ᶜ + k ≤ n := by
  obtain ⟨T,ht,hr⟩ := baseRank_attained hb (H.crossing p)ᶜ
  have hcard := card_sdiff_add_card_inter T (H.crossing p)
  rw [sdiff_eq_inter_compl,hr,Frame.tree_card H ht] at hcard
  have := H.partition_tree ht p hp
  omega

lemma retains (hs : H.StrongOn S q) (hq : 0 < q) (hqb : q ≤ b)
    (hA : A ⊆ S) (hu : UnionOf H.trees b A)
    (he : A.card = b * baseRank H.trees U + (S \ U).card) :
    H.StrongOn A q := by
  intro k p hp
  let I := (H.crossing p)ᶜ
  let r := baseRank H.trees
  have hb := hs.trees_nonempty hq
  obtain ⟨hout,hin⟩ := saturated hA hu he
  have hI : r I + k ≤ n := internal_rank hb p hp
  have hs' : r (U ∪ I) + r (U ∩ I) ≤ r U + r I :=
    baseRank_submod hb H.trees_exchange U I
  have hnat : r (U ∪ I) + r (U ∩ I) + k ≤ r U + n := by omega
  have hcomp : (r (U ∪ I):ℝ) + r (U ∩ I) + k ≤ (r U:ℝ) + n := by exact_mod_cast hnat
  have hmono : (r (U ∩ I):ℝ) ≤ r U := Nat.cast_le.mpr (mono hb inter_subset_left)
  have hin' : (b:ℝ) * r U ≤ ((A ∩ U) \ I).card + (b:ℝ) * r (U ∩ I) := by
    have h : ((A ∩ U) ∩ I).card ≤ b * r (U ∩ I) := by
      rw [inter_assoc]
      exact hu.rank _
    have hc : b * r U ≤ ((A ∩ U) \ I).card + b * r (U ∩ I) := by
      rw [← show (A ∩ U).card = b * r U from hin,← card_sdiff_add_card_inter (A ∩ U) I]
      exact Nat.add_le_add_left h _
    exact_mod_cast hc
  have hsum : (H.crossing p ∩ A).card = ((A ∩ U) \ I).card + (S \ (U ∪ I)).card := by
    have hi : ((H.crossing p ∩ A) ∩ U) = ((A ∩ U) \ I) := by ext; simp [I]; tauto
    have ho : ((H.crossing p ∩ A) \ U) = S \ (U ∪ I) := by
      rw [show S \ (U ∪ I) = (S \ U) \ I by ext; simp; tauto,← hout]
      ext; simp [I]; tauto
    exact (card_inter_add_card_sdiff (H.crossing p ∩ A) U).symm.trans (by rw [hi,ho])
  have hproj : q * n ≤ q * r (U ∪ I) + ((S \ (U ∪ I)).card:ℝ) := hs.projected hb _
  rw [hsum,Nat.cast_add]
  linarith only [hproj,hin',mul_le_mul_of_nonneg_left hcomp hq.le,
    mul_le_mul_of_nonneg_right hqb (sub_nonneg.mpr hmono)]

theorem maximum_forests (hs : H.StrongOn S q) (hq : 0 < q) :
    ∃ A ⊆ S, UnionOf H.trees ⌈q⌉₊ A ∧ H.StrongOn A q ∧
      ∀ E ⊆ S, UnionOf H.trees ⌈q⌉₊ E → E.card ≤ A.card := by
  obtain ⟨A,hA,hu,U,he⟩ := max_union (hs.trees_nonempty hq) H.trees_exchange
    (Nat.ceil_pos.mpr hq) S
  exact ⟨A,hA,hu,hs.retains hq (Nat.le_ceil _) hA hu he,
    fun E hE h ↦ (h.upper hE U).trans he.ge⟩

end ThinTrees.Graph.StrongOn
