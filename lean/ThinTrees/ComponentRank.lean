module

public import ThinTrees.UnionRank
public import ThinTrees.Graphic

@[expose] public section
/-! # The component partition realizing graphic rank -/

noncomputable section
namespace ThinTrees.UnionRank
open Finset
variable {n m : ℕ} {G : Graph (n+1) m} {S T : Finset (Fin m)}

theorem tree_exists (h : G.Connects univ) : G.trees.Nonempty := by
  classical
  let U := univ.filter G.Connects
  obtain ⟨T,ht,hm⟩ := exists_min_image U card ⟨univ,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have hc := (mem_filter.mp ht).2
  refine ⟨T,hc,fun e he => ?_⟩
  have hd : ¬ G.Connects (T.erase e) := by
    intro hu
    exact (not_lt_of_ge (hm _ (mem_filter.mpr ⟨mem_univ _,hu⟩))) (card_erase_lt_of_mem he)
  unfold Graph.Connects at hd
  push Not at hd
  obtain ⟨s,hs,hm⟩ := hd
  have hu (d) (hd : d ∈ T) (hc : G.Cross s d) : d = e :=
    by_contra fun hne => hm d (mem_erase.mpr ⟨hne,hd⟩) hc
  obtain ⟨d,hd,he'⟩ := hc s hs
  exact ⟨s,hu d hd he' ▸ he',hu⟩

theorem witness (ht : T ∈ G.trees) (hm : (T ∩ S).card = baseRank G.trees S)
    (e : Fin m) (he : e ∈ T \ S) :
    ∃ s, G.Cross s e ∧ (∀ d ∈ T, G.Cross s d → d = e) ∧ ∀ d ∈ S, ¬G.Cross s d := by
  obtain ⟨he,he'⟩ := mem_sdiff.mp he
  obtain ⟨s,hse,hs⟩ := ht.2 e he
  refine ⟨s,hse,hs,fun d hd hd' => ?_⟩
  have hdT : d ∉ T := fun h => he' (hs d h hd' ▸ hd)
  have hl := baseRank_le (G.replace_crossing ht hse hs hd') S
  have hsub : T ∩ S ⊂ insert d (T.erase e) ∩ S := by
    refine ⟨?_,fun h => hdT (mem_inter.mp (h (mem_inter.mpr ⟨mem_insert_self _ _,hd⟩))).1⟩
    intro i hi
    obtain ⟨hi,hi'⟩ := mem_inter.mp hi
    exact mem_inter.mpr ⟨mem_insert_of_mem (mem_erase.mpr
      ⟨fun h => he' (h ▸ hi'),hi⟩),hi'⟩
  exact (not_lt_of_ge (hl.trans hm.ge)) (card_lt_card hsub)

/-- Two vertices have the same color when no cut avoiding S separates
them. Every tree edge outside S keeps its own witness after contraction. -/
theorem component_partition (hb : G.trees.Nonempty) (S : Finset (Fin m)) :
    ∃ k, ∃ p : Fin (n+1) → Fin (k+1), Function.Surjective p ∧
      G.crossing p ⊆ Sᶜ ∧ baseRank G.trees S + k = n := by
  classical
  obtain ⟨T,ht,hm⟩ := baseRank_attained hb S
  let I := {s : Fin (n+1) → Bool // ∀ d ∈ S, ¬G.Cross s d}
  let v (i : Fin (n+1)) := fun s : I => s.val i
  let V := Set.range v
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr
    ⟨⟨v 0,Set.mem_range_self _⟩⟩
  let k := Fintype.card V - 1
  let a : V ≃ Fin (k+1) := Fintype.equivFinOfCardEq (show Fintype.card V = k+1 by
    unfold k; omega)
  let p (i : Fin (n+1)) := a ⟨v i, Set.mem_range_self _⟩
  have hp : Function.Surjective p := by
    intro j
    obtain ⟨⟨_,i,rfl⟩,rfl⟩ := a.surjective j
    exact ⟨i,rfl⟩
  have sub : G.crossing p ⊆ Sᶜ := by
    intro d hd
    apply mem_compl.mpr
    intro he
    apply (mem_filter.mp hd).2
    apply a.injective.eq_iff.mpr
    apply Subtype.ext
    funext s
    exact not_not.mp (s.property d he)
  let H : Graph (k+1) m := ⟨p ∘ G.src,p ∘ G.dst⟩
  have ht' : T \ S ∈ H.trees := by
    constructor
    · intro s hs
      obtain ⟨i,j,hij⟩ := hs
      obtain ⟨u,rfl⟩ := hp i
      obtain ⟨w,rfl⟩ := hp j
      obtain ⟨e,he,hc⟩ := ht.1 (s ∘ p) ⟨u,w,hij⟩
      have hne : p (G.src e) ≠ p (G.dst e) := fun h => hc (congrArg s h)
      exact ⟨e,mem_sdiff.mpr ⟨he,mem_compl.mp (sub (mem_filter.mpr ⟨mem_univ _,hne⟩))⟩,hc⟩
    · intro e he
      obtain ⟨s,hc,hu,hs⟩ := witness ht hm e he
      let r (j : Fin (k+1)) := (a.symm j).val ⟨s,hs⟩
      have hr (i) : r (p i) = s i := by simp [r,p,v]
      have heq (d) : H.Cross r d ↔ G.Cross s d := by simp [Graph.Cross,H,hr]
      exact ⟨r,(heq e).mpr hc,fun d hd h => hu d (mem_sdiff.mp hd).1 ((heq d).mp h)⟩
  refine ⟨k,p,hp,sub,?_⟩
  have := Frame.tree_card H ht'
  have := Frame.tree_card G ht
  have := card_sdiff_add_card_inter T S
  omega

end ThinTrees.UnionRank
