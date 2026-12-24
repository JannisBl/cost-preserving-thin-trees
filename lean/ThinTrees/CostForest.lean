module

public import ThinTrees.Statement

@[expose] public section

/-! # Independence in a graphic factor

A forest has a witness cut for each of its edges. We find such cuts
by reachability with the edge omitted. A maximal forest in a connected
set of allowed labels extends to a spanning tree using just those labels.
-/

namespace ThinTrees.CostLP
open Finset

variable {n m : ℕ} {G : Graph n m} {I T A : Finset (Fin m)}

def Forest (G : Graph n m) (I : Finset (Fin m)) : Prop :=
  ∀ e ∈ I, ∃ s, G.Cross s e ∧ ∀ f ∈ I, G.Cross s f → f = e

def step (G : Graph n m) (I : Finset (Fin m)) (W : Finset (Fin n)) : Finset (Fin n) :=
  W ∪ ((I.filter fun e => G.src e ∈ W).image G.dst) ∪
    ((I.filter fun e => G.dst e ∈ W).image G.src)

def reach (G : Graph n m) (I : Finset (Fin m)) (u : Fin n) : ℕ → Finset (Fin n)
  | 0 => {u}
  | k+1 => step G I (reach G I u k)

def acyclic (G : Graph n m) (I : Finset (Fin m)) : Bool :=
  decide (∀ e ∈ I, G.dst e ∉ reach G (I.erase e) (G.src e) n)

lemma self_reach (u : Fin n) (k : ℕ) : u ∈ reach G I u k := by
  induction k with
  | zero => simp [reach]
  | succ k ih => exact mem_union_left _ (mem_union_left _ ih)

lemma stable (G : Graph n m) (I : Finset (Fin m)) (u : Fin n) :
    step G I (reach G I u n) = reach G I u n := by
  have aux (k : ℕ) :
      step G I (reach G I u k) = reach G I u k ∨ k < (reach G I u k).card := by
    induction k with
    | zero => right; simp [reach]
    | succ k ih =>
      rcases ih with h|h
      · left; rwa [reach,h]
      by_cases he : step G I (reach G I u k.succ) = reach G I u k.succ
      · exact Or.inl he
      have hne : reach G I u k.succ ≠ reach G I u k := by
        intro hh
        exact he (by rw [hh]; exact hh)
      have hlt : reach G I u k ⊂ reach G I u k.succ :=
        ⟨subset_union_left.trans subset_union_left,fun h => hne (Subset.antisymm h (subset_union_left.trans subset_union_left))⟩
      exact Or.inr (Nat.lt_of_le_of_lt h (card_lt_card hlt))
  exact (aux n).resolve_right (not_lt.mpr (by simpa using card_le_univ (reach G I u n)))

lemma acyclic_iff : acyclic G I = true ↔ Forest G I := by
  rw [acyclic,decide_eq_true_eq]
  constructor
  · intro h e he
    let W := reach G (I.erase e) (G.src e) n
    have hs : step G (I.erase e) W = W := stable _ _ _
    let s := fun v => decide (v ∈ W)
    refine ⟨s,?_,?_⟩
    · simp [Graph.Cross,s,W,self_reach,h e he]
    intro f hf hcross
    by_contra hn
    have hfe := mem_erase.mpr ⟨hn,hf⟩
    have hh : G.src f ∈ W ↔ G.dst f ∈ W := by
      constructor
      · intro hv
        exact hs ▸ (show G.dst f ∈ step G (I.erase e) W from
          mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨f,mem_filter.mpr ⟨hfe,hv⟩,rfl⟩)))
      · intro hv
        exact hs ▸ (show G.src f ∈ step G (I.erase e) W from
          mem_union_right _ (mem_image.mpr ⟨f,mem_filter.mpr ⟨hfe,hv⟩,rfl⟩))
    exact hcross (by simp [s,hh])
  intro h e he hd
  obtain ⟨s,hs,hf⟩ := h e he
  have hsame (f) (hfe : f ∈ I.erase e) : s (G.src f) = s (G.dst f) :=
    by_contradiction fun hh => (mem_erase.mp hfe).1 (hf _ (mem_erase.mp hfe).2 hh)
  have aux (k : ℕ) (v : Fin n) (hv : v ∈ reach G (I.erase e) (G.src e) k) :
      s (G.src e) = s v := by
    induction k generalizing v with
    | zero => simpa [reach] using congrArg s (show G.src e = v from by simpa [reach,eq_comm] using hv)
    | succ k ih =>
      simp only [reach,step,mem_union,mem_image,mem_filter] at hv
      rcases hv with (hv|⟨f,⟨hf',hu⟩,rfl⟩)|⟨f,⟨hf',hu⟩,rfl⟩
      · exact ih _ hv
      · exact (ih _ hu).trans (hsame f hf')
      · exact (ih _ hu).trans (hsame f hf').symm
  exact hs (aux n _ hd)

lemma Forest.mono (ht : Forest G T) (hi : I ⊆ T) : Forest G I := by
  intro e he
  obtain ⟨s,hs,h⟩ := ht _ (hi he)
  exact ⟨s,hs,fun f hf => h f (hi hf)⟩

lemma Forest.insert_edge {s : Fin n → Bool} {e : Fin m} (hi : Forest G I)
    (he : G.Cross s e) (hs : ∀ f ∈ I, ¬ G.Cross s f) : Forest G (insert e I) := by
  intro f hf
  rcases mem_insert.mp hf with rfl|hf
  · exact ⟨s,he,fun g hg hg' =>
      (mem_insert.mp hg).resolve_right fun h => hs g h hg'⟩
  obtain ⟨r,hr,h⟩ := hi _ hf
  by_cases hre : G.Cross r e
  · let t := fun v => r v != s v
    have hx (g : Fin m) : G.Cross t g ↔
        (G.Cross r g ∧ ¬ G.Cross s g) ∨ (¬ G.Cross r g ∧ G.Cross s g) := by
      unfold Graph.Cross t
      cases r (G.src g) <;> cases r (G.dst g) <;>
        cases s (G.src g) <;> cases s (G.dst g) <;> decide
    refine ⟨t,(hx f).mpr (.inl ⟨hr,hs f hf⟩),fun g hg hg' => ?_⟩
    rcases mem_insert.mp hg with rfl|hg
    · rcases (hx _).mp hg' with h'|h'
      · exact (h'.2 he).elim
      · exact (h'.1 hre).elim
    rcases (hx _).mp hg' with h'|h'
    · exact h _ hg h'.1
    · exact (hs _ hg h'.2).elim
  refine ⟨r,hr,fun g hg hg' => ?_⟩
  rcases mem_insert.mp hg with rfl|hg
  · exact (hre hg').elim
  exact h _ hg hg'

lemma Forest.extend (hi : Forest G I) (ha : I ⊆ A) (hc : G.Connects A) :
    ∃ T ∈ G.trees, I ⊆ T ∧ T ⊆ A := by
  classical
  let S := A.powerset.filter fun T => I ⊆ T ∧ Forest G T
  have hS : S.Nonempty := ⟨I,mem_filter.mpr ⟨mem_powerset.mpr ha,Subset.refl _,hi⟩⟩
  obtain ⟨T,ht,hmax⟩ := S.exists_max_image card hS
  obtain ⟨ht',hit,hf⟩ := mem_filter.mp ht
  have hta := mem_powerset.mp ht'
  refine ⟨T,⟨?_,hf⟩,hit,hta⟩
  intro s hs
  by_contra hn
  have hmiss : ∀ f ∈ T, ¬ G.Cross s f := fun f h h' => hn ⟨f,h,h'⟩
  obtain ⟨e,he,he'⟩ := hc _ hs
  have hnew : insert e T ∈ S := mem_filter.mpr ⟨mem_powerset.mpr (insert_subset he hta),
    hit.trans (subset_insert _ _),hf.insert_edge he' hmiss⟩
  have hh := hmax _ hnew
  rw [card_insert_of_notMem (fun h => hmiss e h he')] at hh
  omega

end ThinTrees.CostLP
