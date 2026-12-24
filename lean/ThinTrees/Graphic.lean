module

public import ThinTrees.Statement
public import ThinTrees.Exchange

@[expose] public section
/-!
# Exchange for spanning trees

An edge of a tree has a cut crossed by that edge alone. Replacing the edge
by any other edge crossing this cut preserves connectivity and gives
explicit witness cuts for all the edges of the new tree.
-/

namespace ThinTrees

private def cutXor {n : ℕ} (s r : Fin n → Bool) : Fin n → Bool :=
  fun i => s i != r i

private theorem xor_ne_iff (a b c d : Bool) :
    (a != c) ≠ (b != d) ↔
      (a ≠ b ∧ ¬ (c ≠ d)) ∨ (¬ (a ≠ b) ∧ c ≠ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem cross_cutXor {n m : ℕ} (G : Graph n m) (s r : Fin n → Bool) (e : Fin m) :
    G.Cross (cutXor s r) e ↔
      (G.Cross s e ∧ ¬ G.Cross r e) ∨ (¬ G.Cross s e ∧ G.Cross r e) :=
  xor_ne_iff (s (G.src e)) (s (G.dst e)) (r (G.src e)) (r (G.dst e))

/-- The replacement edge only needs to cross the witness cut. -/
theorem Graph.replace_crossing {n m : ℕ} (G : Graph n m) {A : Finset (Fin m)}
    (hA : A ∈ G.trees) {s : Fin n → Bool} {e f : Fin m} (hes : G.Cross s e)
    (hs : ∀ i ∈ A, G.Cross s i → i = e) (hfs : G.Cross s f) :
    insert f (A.erase e) ∈ G.trees := by
  have hno (g : Fin m) (hg : g ∈ A.erase e) : ¬ G.Cross s g := by
    obtain ⟨hne, hgA⟩ := Finset.mem_erase.mp hg
    exact fun hgs => hne (hs g hgA hgs)
  refine ⟨?_, ?_⟩
  · -- If the new set missed r, only e could cross r in A.
    intro r hr
    by_contra h
    have hnot (g : Fin m) (hg : g ∈ insert f (A.erase e)) : ¬ G.Cross r g :=
      fun hgr => h ⟨g, hg, hgr⟩
    obtain ⟨i, hi, hir⟩ := hA.1 r hr
    have hie : i = e := by
      by_contra hne
      exact hnot i (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hi⟩)) hir
    have her : G.Cross r e := hie ▸ hir
    -- The two cuts differ on f. Their XOR must be crossed by A.
    have hfr := hnot f (Finset.mem_insert_self _ _)
    have hfq : G.Cross (cutXor s r) f :=
      (cross_cutXor G s r f).2 (Or.inl ⟨hfs, hfr⟩)
    obtain ⟨j, hj, hjq⟩ := hA.1 (cutXor s r) ⟨G.src f, G.dst f, hfq⟩
    rcases (cross_cutXor G s r j).1 hjq with ⟨hjs, hjr⟩ | ⟨hjs, hjr⟩
    · have hje := hs j hj hjs
      exact hjr (hje.symm ▸ her)
    · have hje : j ≠ e := fun hje => hjs (hje.symm ▸ hes)
      exact hnot j (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hje, hj⟩)) hjr
  · intro g hg
    rcases Finset.mem_insert.mp hg with hgf | hg'
    · -- The new edge inherits the removed edge's cut.
      subst g
      refine ⟨s, hfs, ?_⟩
      intro i hi his
      rcases Finset.mem_insert.mp hi with hif | hi'
      · exact hif
      · exact (hno i hi' his).elim
    · obtain ⟨r, hgr, hr⟩ := hA.2 g (Finset.mem_erase.mp hg').2
      by_cases hfr : G.Cross r f
      · -- Cancel f by taking XOR with s. Every surviving old edge keeps
        -- its crossing status since none of them crosses s.
        refine ⟨cutXor r s, (cross_cutXor G r s g).2 (Or.inl ⟨hgr, hno g hg'⟩), ?_⟩
        intro i hi hiq
        rcases Finset.mem_insert.mp hi with hif | hi'
        · subst i
          rcases (cross_cutXor G r s f).1 hiq with h | h
          · exact (h.2 hfs).elim
          · exact (h.1 hfr).elim
        · rcases (cross_cutXor G r s i).1 hiq with h | h
          · exact hr i (Finset.mem_erase.mp hi').2 h.1
          · exact (hno i hi' h.2).elim
      · refine ⟨r, hgr, ?_⟩
        intro i hi hir
        rcases Finset.mem_insert.mp hi with hif | hi'
        · subst i
          exact (hfr hir).elim
        · exact hr i (Finset.mem_erase.mp hi').2 hir

/-- A tree edge can be exchanged for an edge of any other tree that
crosses its witness cut. -/
theorem Graph.trees_exchange {n m : ℕ} (G : Graph n m) : HasExchange G.trees := by
  intro A hA T hT e he heT
  obtain ⟨s, hes, hs⟩ := hA.2 e he
  obtain ⟨f, hf, hfs⟩ := hT.1 s ⟨G.src e, G.dst e, hes⟩
  have hfA : f ∉ A := by
    intro h
    have hfe := hs f h hfs
    exact heT (hfe ▸ hf)
  exact ⟨f, hf, hfA, G.replace_crossing hA hes hs hfs⟩

/-- Exchange decreases the number of edges outside the target tree.
Once one tree contains the other, the witness cuts force equality. -/
theorem Graph.tree_card_eq {n m : ℕ} (G : Graph n m) {T U : Finset (Fin m)}
    (hT : T ∈ G.trees) (hU : U ∈ G.trees) : T.card = U.card := by
  let P : ℕ → Prop := fun k => ∀ A ∈ G.trees, (A \ U).card = k → A.card = U.card
  suffices h : ∀ k, P k from h _ T hT rfl
  intro j
  refine Nat.strong_induction_on (motive := P) j ?_
  intro k ih A hA hcard
  by_cases hsub : A ⊆ U
  · have hUA : U ⊆ A := by
      intro e he
      obtain ⟨s, hes, hs⟩ := hU.2 e he
      obtain ⟨f, hf, hfs⟩ := hA.1 s ⟨G.src e, G.dst e, hes⟩
      have hfe := hs f (hsub hf) hfs
      exact hfe ▸ hf
    exact congrArg Finset.card (Finset.Subset.antisymm hsub hUA)
  obtain ⟨e, heA, heU⟩ := Finset.not_subset.mp hsub
  obtain ⟨f, hfU, hfA, hB⟩ := G.trees_exchange A hA U hU e heA heU
  have hdec : (insert f (A.erase e) \ U).card < k := by
    have hdiff : insert f (A.erase e) \ U ⊆ (A \ U).erase e := by
      intro i hi
      obtain ⟨hiB, hiU⟩ := Finset.mem_sdiff.mp hi
      rcases Finset.mem_insert.mp hiB with hif | hi'
      · subst i
        exact (hiU hfU).elim
      · obtain ⟨hne, hiA⟩ := Finset.mem_erase.mp hi'
        exact Finset.mem_erase.mpr ⟨hne, Finset.mem_sdiff.mpr ⟨hiA, hiU⟩⟩
    rw [← hcard]
    exact lt_of_le_of_lt (Finset.card_le_card hdiff)
      (Finset.card_erase_lt_of_mem (Finset.mem_sdiff.mpr ⟨heA, heU⟩))
  have hBcard := ih _ hdec _ hB rfl
  have hnew : f ∉ A.erase e := fun h => hfA (Finset.mem_erase.mp h).2
  rw [Finset.card_insert_of_notMem hnew, Finset.card_erase_add_one heA] at hBcard
  exact hBcard

end ThinTrees
