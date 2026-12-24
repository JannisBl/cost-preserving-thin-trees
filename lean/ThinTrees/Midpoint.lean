module

public import ThinTrees.MidpointAverage
public import ThinTrees.MidpointComplete
public import ThinTrees.Choice

@[expose] public section

/-!
# Lemma 3.2 and the moves used by deterministic halving

Here `O` is the active list. All matrix and grid constraints and the objective
are indexed by symbols in `O`, while the free and positive sets passed to
`CanChoose` use the original labels.
-/

noncomputable section
namespace ThinTrees.Midpoint

variable {V G B : Type*} {m : ℕ} {O : Finset (Fin m)}

/-- Restrict the signs to the active symbols. -/
def signs (O R : Finset (Fin m)) (e : ↥O) : ℝ :=
  if e.val ∈ R then 1 else -1

def free (O U : Finset (Fin m)) : Finset ↥O := U.subtype (· ∈ O)

namespace Program
variable (P : Program V (↥O) G B)

def costScore : Score m := fun U R => P.value (signs O R) (free O U)

theorem canChoose : CanChoose O (-P.costScore) := by
  intro U R hU _ hd
  simp only [Pi.neg_apply, costScore]
  constructor
  · intro e he
    let i : ↥O := ⟨e, hU he⟩
    have heR := Finset.disjoint_left.mp hd he
    have hbr : Branch (signs O R) (signs O R) (signs O (insert e R))
        (free O (U.erase e)) {i} := by
      refine ⟨?_, by simp, ?_, ?_⟩
      · simp [free, i]
      · intro j hj
        have hne : j.val ≠ e := by
          intro h
          exact hj (Finset.mem_union_right _ (Finset.mem_singleton.mpr (Subtype.ext h)))
        simp [signs, hne]
      · intro j hj
        obtain rfl := Finset.mem_singleton.mp hj
        simp [i, signs, heR]
    have heq : free O (U.erase e) ∪ {i} = free O U := by
      ext j
      simp only [free, Finset.mem_union, Finset.mem_singleton, Finset.mem_subtype,
        Finset.mem_erase, Subtype.ext_iff, i]
      grind
    have h := P.value_midpoint hbr
    rw [heq] at h
    linarith only [h]
  · intro e he f hf hef
    let i : ↥O := ⟨e, hU he⟩
    let j : ↥O := ⟨f, hU hf⟩
    have heR := Finset.disjoint_left.mp hd he
    have hfR := Finset.disjoint_left.mp hd hf
    have hbr : Branch (signs O R) (signs O (insert e R)) (signs O (insert f R))
        (free O ((U.erase e).erase f)) {i,j} := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [free, i, j]
      · exact Finset.card_insert_le _ _ |>.trans (by simp)
      · intro k hk
        have hne : k.val ≠ e := by
          intro h
          exact hk (Finset.mem_union_right _ (Finset.mem_insert.mpr (.inl (Subtype.ext h))))
        have hnf : k.val ≠ f := by
          intro h
          exact hk (Finset.mem_union_right _
            (Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr (Subtype.ext h)))))
        simp [signs, hne, hnf]
      · intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> simp [i, j, signs, heR, hfR, hef, hef.symm]
    have heq : free O ((U.erase e).erase f) ∪ {i,j} = free O U := by
      ext k
      simp only [free, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_subtype, Finset.mem_erase, Subtype.ext_iff, i, j]
      grind
    have h := P.value_midpoint hbr
    rw [heq] at h
    linarith only [h]

/-- The objective of the complete assignment dual, in normalized units. -/
def dual (R : Finset (Fin m)) (M : Matrix V V ℝ) : ℝ :=
  P.objective M (fun e => if e.val ∈ R then min (P.p e) (P.read M e) else 0)

/-- The first assertion of Lemma 3.2 for a bounded feasible dual matrix. -/
theorem complete [Fintype V] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    (R : Finset (Fin m)) (M : Matrix V V ℝ) (hm : Semi M) (hd : ∀ i j, M i j ≤ 2)
    (v : V → H) (hv : ∀ i j, M i j = ‖v i - v j‖ ^ 2) :
    P.dual R M ≤ P.costScore ∅ R := by
  have hs (e : ↥O) : signs O R e = 1 ∨ signs O R e = -1 := by
    unfold signs
    split <;> simp
  have h := P.dual_le_value M (signs O R) hm hd hs v hv
  have hr : P.reward M (signs O R) =
      fun e => if e.val ∈ R then min (P.p e) (P.read M e) else 0 := by
    funext e
    by_cases he : e.val ∈ R <;> norm_num [reward, signs, he]
  have hf : free O ∅ = ∅ := by ext; simp [free]
  rw [hr] at h
  rw [costScore, hf]
  exact h

end Program
end ThinTrees.Midpoint
