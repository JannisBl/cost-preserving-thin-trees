module

public import ThinTrees.Assign
public import ThinTrees.ComponentRank

@[expose] public section
/-! # Integer Nash-Williams–Tutte tree packing with capacities -/

noncomputable section
namespace ThinTrees
open Finset UnionRank

theorem treePacking : TreePackingTheorem := by
  intro n m G cap b hp
  rcases Nat.eq_zero_or_pos b with rfl|hb
  · exact ⟨fun _ => ∅,fun i => Fin.elim0 i,by simp⟩
  cases n with
  | zero =>
    refine ⟨fun _ => ∅,fun _ => ⟨?_,by simp⟩,by simp [mark]⟩
    intro s hs
    obtain ⟨i,_,_⟩ := hs
    exact Fin.elim0 i
  | succ n =>
    have hcon : G.Connects univ := by
      intro s hs
      let p (i) : Fin 2 := if s i then 1 else 0
      obtain ⟨i,j,hij⟩ := hs
      have hu : Function.Surjective p := by
        intro k
        have hx : (s i = false ∧ s j = true) ∨ (s j = false ∧ s i = true) := by
          revert hij
          cases s i <;> cases s j <;> decide
        rcases hx with ⟨hi,hj⟩ | ⟨hj,hi⟩
        · fin_cases k
          · exact ⟨i,by simp [p,hi]⟩
          · exact ⟨j,by simp [p,hj]⟩
        · fin_cases k
          · exact ⟨j,by simp [p,hj]⟩
          · exact ⟨i,by simp [p,hi]⟩
      have h := hp 1 p hu
      have hn : (G.crossing p).Nonempty := by
        by_contra! he
        simp [he] at h
        omega
      obtain ⟨e,he⟩ := hn
      exact ⟨e,mem_univ _,fun h => (mem_filter.mp he).2 (by simp [p,h])⟩
    have ht := tree_exists hcon
    have hg : Good G.trees (fun _ : Fin b => ∅) cap n := by
      intro S
      obtain ⟨k,p,hu,hs,he⟩ := component_partition ht S
      have hlo : b * k ≤ outside cap S := by
        refine (hp k p hu).trans ?_
        unfold outside
        rw [show (∑ e, if e ∈ S then 0 else cap e) = ∑ e ∈ Sᶜ, cap e by
          rw [show Sᶜ = univ.filter (fun e => e ∉ S) by ext; simp, sum_filter]; simp]
        exact sum_le_sum_of_subset hs
      simp only [value,total,empty_union,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
      conv_lhs => rw [← he,mul_add]
      exact Nat.add_le_add_left hlo _
    obtain ⟨V,hv,hcap⟩ := assign ht G.trees_exchange (fun T h => Frame.tree_card G h)
      hb _ _ hg
    exact ⟨V,hv,fun e => by simpa [mark] using hcap e⟩

end ThinTrees
