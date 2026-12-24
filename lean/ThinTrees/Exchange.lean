module

public import Mathlib

@[expose] public section
/-!
# Exchange and completion inside the union of two edge sets

We use finite sets of labelled edges throughout. The exchange property alone
suffices for both arguments. A family may consist of all bases of a matroid
or of the bases that lie in a specified face of its base polytope.
-/

noncomputable section

namespace ThinTrees

/-- The one-sided basis exchange axiom on a finite ground set. -/
def HasExchange {m : ℕ} (B : Set (Finset (Fin m))) : Prop :=
  ∀ A ∈ B, ∀ T ∈ B, ∀ e ∈ A, e ∉ T →
    ∃ f ∈ T, f ∉ A ∧ insert f (A.erase e) ∈ B

/-- Convert the exchange axiom of a mathlib matroid to finite sets. -/
theorem matroidBases_exchange {m : ℕ} (M : Matroid (Fin m)) :
    HasExchange {A : Finset (Fin m) | M.IsBase (↑A : Set (Fin m))} := by
  intro A hA T hT e heA heT
  change M.IsBase (↑A : Set (Fin m)) at hA
  change M.IsBase (↑T : Set (Fin m)) at hT
  obtain ⟨f, hf, hnew⟩ := hA.exchange hT (e := e) ⟨heA, heT⟩
  refine ⟨f, hf.1, hf.2, ?_⟩
  change M.IsBase (↑(insert f (A.erase e)) : Set (Fin m))
  rw [Finset.coe_insert, Finset.coe_erase]
  exact hnew

/-- Extend the independent set I using only elements of the prescribed base T.
Choose an extension U with as few elements outside T as possible. Exchanging
an element outside both I and T preserves I and contradicts minimality. -/
theorem complete_inside_union {m : ℕ} (B : Set (Finset (Fin m))) (hB : HasExchange B)
    (I T : Finset (Fin m)) (hI : ∃ A ∈ B, I ⊆ A) (hT : T ∈ B) :
    ∃ U ∈ B, I ⊆ U ∧ U ⊆ I ∪ T := by
  classical
  let candidates := (Finset.univ : Finset (Finset (Fin m))).filter
    (fun U => U ∈ B ∧ I ⊆ U)
  have hne : candidates.Nonempty := by
    obtain ⟨A, hA, hIA⟩ := hI
    exact ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ A, hA, hIA⟩⟩
  obtain ⟨U, hU, hmin⟩ :=
    Finset.exists_min_image candidates (fun V => (V \ T).card) hne
  obtain ⟨hUB, hIU⟩ := (Finset.mem_filter.mp hU).2
  refine ⟨U, hUB, hIU, ?_⟩
  intro e he
  by_contra hout
  have heT : e ∉ T := fun h => hout (Finset.mem_union.mpr (Or.inr h))
  obtain ⟨f, hfT, _, hnew⟩ := hB U hUB T hT e he heT
  let V := insert f (U.erase e)
  have hIV : I ⊆ V := by
    intro d hd
    have hde : d ≠ e := by
      intro h
      subst d
      exact hout (Finset.mem_union.mpr (Or.inl hd))
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hde, hIU hd⟩))
  have hV : V ∈ candidates :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ V, hnew, hIV⟩
  have heV : e ∉ V := by
    intro h
    rcases Finset.mem_insert.mp h with hef | h'
    · apply heT
      rw [hef]
      exact hfT
    · exact (Finset.mem_erase.mp h').1 rfl
  have hlt : V \ T ⊂ U \ T := by
    constructor
    · intro d hd
      obtain ⟨hdV, hdT⟩ := Finset.mem_sdiff.mp hd
      refine Finset.mem_sdiff.mpr ⟨?_, hdT⟩
      rcases Finset.mem_insert.mp hdV with hdf | hdU
      · subst d
        exact (hdT hfT).elim
      · exact (Finset.mem_erase.mp hdU).2
    · intro hsub
      exact heV (Finset.mem_sdiff.mp (hsub (Finset.mem_sdiff.mpr ⟨he, heT⟩))).1
  exact (not_lt_of_ge (hmin V hV)) (Finset.card_lt_card hlt)

/-- In a basis exchange, the incoming element can be chosen so that the
reverse exchange is valid as well. First collect in Y all the elements of T
that cannot replace e in A. Complete Y inside Y ∪ A. The resulting base
must contain e. Now complete Y together with e inside T ∪ {e}. -/
theorem symmetric_exchange {m : ℕ} (B : Set (Finset (Fin m))) (hB : HasExchange B)
    (A T : Finset (Fin m)) (hA : A ∈ B) (hT : T ∈ B) (e : Fin m)
    (heA : e ∈ A) (heT : e ∉ T) :
    ∃ f ∈ T, f ∉ A ∧ insert f (A.erase e) ∈ B ∧ insert e (T.erase f) ∈ B := by
  classical
  let Y := T.filter (fun f => f ∈ A ∨ insert f (A.erase e) ∉ B)
  have hYT : Y ⊆ T := fun _ h => (Finset.mem_filter.mp h).1
  obtain ⟨U, hU, hYU, hUsub⟩ := complete_inside_union B hB Y A ⟨T, hT, hYT⟩ hA
  have heU : e ∈ U := by
    by_contra hout
    obtain ⟨g, hgU, hgA, hswap⟩ := hB A hA U hU e heA hout
    have hgY : g ∈ Y := (Finset.mem_union.mp (hUsub hgU)).resolve_right hgA
    exact ((Finset.mem_filter.mp hgY).2.resolve_left hgA) hswap
  have hI : insert e Y ⊆ U := by
    intro d hd
    rcases Finset.mem_insert.mp hd with hde | hdY
    · rw [hde]
      exact heU
    · exact hYU hdY
  obtain ⟨V, hV, hIV, hVsub⟩ :=
    complete_inside_union B hB (insert e Y) T ⟨U, hU, hI⟩ hT
  have heV : e ∈ V := hIV (Finset.mem_insert_self _ _)
  obtain ⟨f, hfT, hfV, hW⟩ := hB V hV T hT e heV heT
  have hfY : f ∉ Y := fun h => hfV (hIV (Finset.mem_insert.mpr (Or.inr h)))
  have hfA : f ∉ A :=
    fun h => hfY (Finset.mem_filter.mpr ⟨hfT, Or.inl h⟩)
  have hforward : insert f (A.erase e) ∈ B := by
    by_contra h
    exact hfY (Finset.mem_filter.mpr ⟨hfT, Or.inr h⟩)
  -- W is a base contained in T, hence W = T by the exchange axiom.
  have hWT : insert f (V.erase e) ⊆ T := by
    intro d hd
    rcases Finset.mem_insert.mp hd with hdf | hd'
    · rw [hdf]
      exact hfT
    obtain ⟨hde, hdV⟩ := Finset.mem_erase.mp hd'
    rcases Finset.mem_union.mp (hVsub hdV) with hdi | hdT
    · exact hYT ((Finset.mem_insert.mp hdi).resolve_left hde)
    · exact hdT
  have hTW : T ⊆ insert f (V.erase e) := by
    intro d hdT
    by_contra hdW
    obtain ⟨g, hgW, hgT, _⟩ := hB T hT _ hW d hdT hdW
    exact hgT (hWT hgW)
  have hreverse : insert e (T.erase f) = V := by
    ext d
    constructor
    · intro hd
      rcases Finset.mem_insert.mp hd with hde | hd'
      · rw [hde]
        exact heV
      obtain ⟨hdf, hdT⟩ := Finset.mem_erase.mp hd'
      exact (Finset.mem_erase.mp ((Finset.mem_insert.mp (hTW hdT)).resolve_left hdf)).2
    · intro hd
      by_cases hde : d = e
      · exact Finset.mem_insert.mpr (Or.inl hde)
      have hdT := hWT (Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hde, hd⟩)))
      have hdf : d ≠ f := by
        intro h
        subst d
        exact hfV hd
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hdf, hdT⟩))
  refine ⟨f, hfT, hfA, hforward, ?_⟩
  rw [hreverse]
  exact hV

end ThinTrees
