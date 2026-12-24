module

public import ThinTrees.ClosureSearch

@[expose] public section

/-! # Excluding one site at a time, Section 2.3 -/

noncomputable section
namespace ThinTrees.Closure
open Finset

variable {n m : ℕ} {G : Graph n m} {q : ℝ} {S Y : Finset (Fin n)}

def MinimalDense (G : Graph n m) (q : ℝ) (Y : Finset (Fin n)) :=
  Dense G q Y ∧ ∀ Z ⊂ Y, ¬ Dense G q Z

/-- At one stage all choices of an excluded vertex and the two
vertices forced inside give at most n³ calls to the cut solver. -/
abbrev Triple (n : ℕ) := Fin n × Fin n × Fin n

theorem triples (n : ℕ) : Fintype.card (Triple n) = n^3 := by
  simp [Triple]
  ring

namespace Solver

/-- The last index counts the batches of exclusion tests, including
the final test when no further exclusion is possible. -/
inductive Exclusions (L : Solver n m) (G : Graph n m) (q : ℝ) :
    Finset (Fin n) → Finset (Fin n) → ℕ → Prop
  | stop {S : Finset (Fin n)} (none : ∀ v ∈ S, ¬ L.pairTest G q (S.erase v)) : Exclusions L G q S S 1
  | drop {S Y : Finset (Fin n)} {h : ℕ} {v : Fin n} (hv : v ∈ S) (good : L.pairTest G q (S.erase v))
      (tail : Exclusions L G q (S.erase v) Y h) : Exclusions L G q S Y (h+1)

variable (L : Solver n m)

theorem exclusions_exist (G : Graph n m) (q : ℝ) (S : Finset (Fin n)) :
    ∃ Y h, L.Exclusions G q S Y h := by
  induction S using strongInductionOn with
  | _ S ih =>
    by_cases h : ∃ v ∈ S, L.pairTest G q (S.erase v)
    · obtain ⟨v,hv,hy⟩ := h
      obtain ⟨Y,k,hk⟩ := ih _ (erase_ssubset hv)
      exact ⟨Y,k+1,.drop hv hy hk⟩
    exact ⟨S,1,.stop (fun v hv hh ↦ h ⟨v,hv,hh⟩)⟩

variable {L}

lemma Exclusions.correct {h} (run : L.Exclusions G q S Y h) (hq : 0 ≤ q)
    (start : L.pairTest G q S) : Y ⊆ S ∧ MinimalDense G q Y ∧ h ≤ S.card := by
  induction run with
  | @stop S hnone =>
    have hsmall (Z : Finset (Fin n)) (hz : Z ⊂ S) (hd : Dense G q Z) : False := by
      obtain ⟨v,hv,hv'⟩ := exists_mem_notMem_of_card_lt_card (card_lt_card hz)
      refine hnone v hv ((L.pair_iff hq).mpr ⟨Z,?_,hd⟩)
      exact fun a ha ↦ mem_erase.mpr ⟨fun he ↦ hv' (he ▸ ha),hz.1 ha⟩
    obtain ⟨Z,hz,hd⟩ := (L.pair_iff hq).mp start
    have he : Z = S := Subset.antisymm hz (by_contra fun hs ↦ hsmall Z ⟨hz,hs⟩ hd)
    subst Z
    exact ⟨Subset.refl _,⟨hd,hsmall⟩,le_trans (by decide : 1 ≤ 2) hd.1⟩
  | @drop S Y h v hv good tail ih =>
    obtain ⟨hsub,hmin,hlen⟩ := ih good
    exact ⟨hsub.trans (erase_subset _ _),hmin,(Nat.add_le_add_right hlen 1).trans
      (card_erase_add_one hv).le⟩

theorem minimal (L : Solver n m) (hq : 0 ≤ q) (hS : Dense G q S) :
    ∃ Y ⊆ S, MinimalDense G q Y ∧ ∃ h, L.Exclusions G q S Y h ∧
      h * Fintype.card (Triple n) ≤ n^4 := by
  obtain ⟨Y,h,run⟩ := L.exclusions_exist G q S
  obtain ⟨hsub,hmin,hlen⟩ := run.correct hq ((L.pair_iff hq).mpr ⟨S,Subset.refl _,hS⟩)
  refine ⟨Y,hsub,hmin,h,run,?_⟩
  have hn : S.card ≤ n := by simpa using card_le_univ S
  rw [triples]
  exact (Nat.mul_le_mul_right _ (hlen.trans hn)).trans (by ring_nf;exact le_rfl)

end Solver
end ThinTrees.Closure
