module

public import ThinTrees.Refinement

@[expose] public section
/-!
# Rank of a finite family of bases

On a family satisfying basis exchange, one base attains the rank of both
members of a nested pair. Applying this to an intersection and a union
gives submodularity by counting elements of the same base.
-/

noncomputable section

namespace ThinTrees

/-- Maximum size of the intersection with a base, with value zero if B is empty. -/
def baseRank {m : ℕ} (B : Set (Finset (Fin m))) (S : Finset (Fin m)) : ℕ :=
  B.toFinite.toFinset.sup (fun T => (T ∩ S).card)

theorem baseRank_le {m : ℕ} {B : Set (Finset (Fin m))} {T : Finset (Fin m)}
    (hT : T ∈ B) (S : Finset (Fin m)) : (T ∩ S).card ≤ baseRank B S := by
  exact Finset.le_sup (f := fun A : Finset (Fin m) => (A ∩ S).card)
    (B.toFinite.mem_toFinset.mpr hT)

theorem baseRank_attained {m : ℕ} {B : Set (Finset (Fin m))} (hne : B.Nonempty)
    (S : Finset (Fin m)) : ∃ T ∈ B, (T ∩ S).card = baseRank B S := by
  obtain ⟨T, hT, heq⟩ := Finset.exists_mem_eq_sup B.toFinite.toFinset
    (B.toFinite.toFinset_nonempty.mpr hne) (fun A => (A ∩ S).card)
  exact ⟨T, B.toFinite.mem_toFinset.mp hT, heq.symm⟩

/-- Translate the finite-set exchange axiom to mathlib's exchange property
and use its equicardinality theorem. -/
private theorem rank_bases_card_eq {m : ℕ} {B : Set (Finset (Fin m))}
    (hex : HasExchange B) {X Y : Finset (Fin m)} (hX : X ∈ B) (hY : Y ∈ B) :
    X.card = Y.card := by
  let P : Set (Fin m) → Prop := fun U => ∃ A ∈ B, (A : Set (Fin m)) = U
  have hp : Matroid.ExchangeProperty P := by
    intro U V hU hV e he
    obtain ⟨A, hA, rfl⟩ := hU
    obtain ⟨T, hT, rfl⟩ := hV
    obtain ⟨f, hfT, hfA, hnew⟩ := hex A hA T hT e he.1 he.2
    refine ⟨f, ⟨hfT, hfA⟩, insert f (A.erase e), hnew, ?_⟩
    rw [Finset.coe_insert, Finset.coe_erase]
  have hx : P (X : Set (Fin m)) := ⟨X, hX, rfl⟩
  have hy : P (Y : Set (Fin m)) := ⟨Y, hY, rfl⟩
  rw [← Set.ncard_coe_finset X, ← Set.ncard_coe_finset Y]
  exact congrArg ENat.toNat (hp.encard_isBase_eq hx hy)

/-- A single base attains the ranks of both sets in a nested pair. -/
theorem baseRank_nested {m : ℕ} {B : Set (Finset (Fin m))} (hne : B.Nonempty)
    (hex : HasExchange B) {L K : Finset (Fin m)} (hLK : L ⊆ K) :
    ∃ U ∈ B, (U ∩ L).card = baseRank B L ∧ (U ∩ K).card = baseRank B K := by
  obtain ⟨A, hA, hAL⟩ := baseRank_attained hne L
  obtain ⟨D, hD, hDK⟩ := baseRank_attained hne K
  -- Complete A ∩ L using only elements of D.
  have hIA : A ∩ L ⊆ A := fun _ h => (Finset.mem_inter.mp h).1
  obtain ⟨U, hU, hIU, hsub⟩ :=
    complete_inside_union B hex (A ∩ L) D ⟨A, hA, hIA⟩ hD
  refine ⟨U, hU, le_antisymm (baseRank_le hU L) ?_, le_antisymm (baseRank_le hU K) ?_⟩
  · rw [← hAL]
    apply Finset.card_le_card
    intro e he
    exact Finset.mem_inter.mpr ⟨hIU he, (Finset.mem_inter.mp he).2⟩
  · -- No new element outside K can enter the completed base.
    have hout : U \ K ⊆ D \ K := by
      intro e he
      obtain ⟨heU, heK⟩ := Finset.mem_sdiff.mp he
      refine Finset.mem_sdiff.mpr ⟨?_, heK⟩
      rcases Finset.mem_union.mp (hsub heU) with heI | heD
      · exact (heK (hLK (Finset.mem_inter.mp heI).2)).elim
      · exact heD
    have hle := Finset.card_le_card hout
    have heq := rank_bases_card_eq hex hU hD
    have hu := Finset.card_sdiff_add_card_inter U K
    have hd := Finset.card_sdiff_add_card_inter D K
    rw [← hDK]
    omega

theorem baseRank_submod {m : ℕ} {B : Set (Finset (Fin m))} (hne : B.Nonempty)
    (hex : HasExchange B) (S T : Finset (Fin m)) :
    baseRank B (S ∪ T) + baseRank B (S ∩ T) ≤ baseRank B S + baseRank B T := by
  have hsub : S ∩ T ⊆ S ∪ T := by
    intro e he
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp he).1)
  obtain ⟨U, hU, hmeet, hjoin⟩ := baseRank_nested hne hex hsub
  have hu : (U ∩ S) ∪ (U ∩ T) = U ∩ (S ∪ T) := by
    ext e
    simp only [Finset.mem_union, Finset.mem_inter]
    tauto
  have hi : (U ∩ S) ∩ (U ∩ T) = U ∩ (S ∩ T) := by
    ext e
    simp only [Finset.mem_inter]
    tauto
  have hcard := Finset.card_union_add_card_inter (U ∩ S) (U ∩ T)
  rw [hu, hi, hjoin, hmeet] at hcard
  exact hcard.le.trans (Nat.add_le_add (baseRank_le hU S) (baseRank_le hU T))

end ThinTrees
