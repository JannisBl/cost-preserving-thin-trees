module

public import ThinTrees.DemandGreedy
public import ThinTrees.OptTimeArithmetic

@[expose] public section
/-! # Computing the minimizing center with rational event weights -/

namespace ThinTrees.Site.Demand.Greedy
open Finset Optimization
variable {d : ℕ} {ι : Type} (I : Finset ι) (E : ι → Finset (Fin d))
  (z : ι → Fin d → ℕ)

def score (S : Finset (Fin d)) (a : Fin d) : ℚ :=
  ∑ i ∈ I.filter (fun i => E i ⊆ S),
    if a ∈ E i then (z i a:ℚ) else (∑ j ∈ E i, (z i j:ℚ)) / (E i).card

theorem score_cast (S : Finset (Fin d)) (a : Fin d) :
    (score I E z S a : ℝ) = after I E (fun i j => (z i j:ℝ)) S a := by
  simp [score,after,pending,expect_eq_sum_div_card]
  apply sum_congr rfl
  intro i _
  split <;> simp

theorem score_work (S : Finset (Fin d)) (a : Fin d) {t : ℕ} (h : ∀ i j, z i j ≤ t) :
    Work (fun _ => False) (1+I.card*(1+d*(t+1+1)+(d+1)+1+(t+1)+1)) (score I E z S a) := by
  let J := I.filter (fun i => E i ⊆ S)
  have he i : (E i).card ≤ d := by simpa using card_le_univ (E i)
  have hz i j : Work (fun _ => False) (t+1) (z i j : ℚ) :=
    (Work.nat _).mono (Nat.succ_le_succ (h i j))
  refine (Work.sum J _ (a := 1+d*(t+1+1)+(d+1)+1+(t+1)) ?_).mono ?_
  · intro i _
    split
    · exact (hz i a).mono (by omega)
    have hf := Work.sum (E i) (fun j => (z i j:ℚ)) (fun j _ => hz i j)
    exact (hf.div (Work.nat (E i).card)).mono (by
      refine le_trans ?_ (Nat.le_add_right _ _)
      have := he i
      gcongr)
  have : J.card ≤ I.card := card_filter_le _ _
  gcongr

def least {α : Type} [LinearOrder α] (S : Finset (Fin d)) (h : S.Nonempty) (f : Fin d → α) :=
  (S.filter (fun i => f i = S.inf' h f)).min' (by
    obtain ⟨i,hi,hf⟩ := exists_mem_eq_inf' h f
    exact ⟨i,mem_filter.mpr ⟨hi,hf.symm⟩⟩)

theorem least_spec {α : Type} [LinearOrder α] (S : Finset (Fin d)) (h : S.Nonempty)
    (f : Fin d → α) : least S h f ∈ S ∧ ∀ j ∈ S, f (least S h f) ≤ f j := by
  have hs : least S h f ∈ S.filter (fun i => f i = S.inf' h f) := min'_mem _ _
  obtain ⟨hi,hf⟩ := mem_filter.mp hs
  exact ⟨hi,fun j hj => hf.le.trans (inf'_le f hj)⟩

def arrange : ℕ → Finset (Fin d) → Equiv.Perm (Fin d) → Equiv.Perm (Fin d)
  | 0,_,π => π
  | k+1,S,π =>
    if h : S.Nonempty then
      let a := least S h (score I E z S)
      let b := least S h π
      arrange k (S.erase a) (π * Equiv.swap a b)
    else π

theorem arrange_spec (k : ℕ) (S : Finset (Fin d)) (π : Equiv.Perm (Fin d)) (hk : S.card ≤ k) :
    let σ := arrange I E z k S π
    Picks I E (fun i j => (z i j:ℝ)) σ S ∧ ∀ c ∉ S, σ c = π c := by
  induction k generalizing S π with
  | zero =>
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)]
    exact ⟨.done, fun _ _ => rfl⟩
  | succ k ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · subst S; simp only [arrange,Finset.not_nonempty_empty,↓reduceDIte]
      exact ⟨.done,fun _ _ => trivial⟩
    let a := least S h (score I E z S)
    let b := least S h π
    let ρ := π * Equiv.swap a b
    obtain ⟨ha,hbest⟩ := least_spec S h (score I E z S)
    obtain ⟨hb,hb'⟩ := least_spec S h π
    have he (i) (hi : i ∉ S) : ρ i = π i := by
      have h₁ : i ≠ a := fun hh => hi (hh.symm ▸ ha)
      have h₂ : i ≠ b := fun hh => hi (hh.symm ▸ hb)
      simp [ρ,Equiv.swap_apply_def,h₁,h₂]
    let σ := arrange I E z k (S.erase a) ρ
    have hs : (S.erase a).card ≤ k := by rw [card_erase_of_mem ha]; omega
    obtain ⟨hσ,hfix⟩ := ih (S.erase a) ρ hs
    have hm (c) (hc : c ∈ S) : ∃ i ∈ S, π i = σ c := by
      let i := π.symm (σ c)
      have hi : π i = σ c := π.apply_symm_apply _
      refine ⟨i,?_,hi⟩
      by_contra hh
      have hh' := hfix i (fun h' => hh ((erase_subset _ _) h'))
      rw [he i hh,hi] at hh'
      exact hh (σ.injective hh' ▸ hc)
    rw [arrange,dite_eq_left h]
    refine ⟨.step a ha ?_ ?_ hσ,fun i hi => (hfix i
      (fun h' => hi ((erase_subset _ _) h'))).trans (he i hi)⟩
    · intro c hc
      obtain ⟨i,hi,he'⟩ := hm c hc
      change σ a ≤ σ c
      rw [hfix a (notMem_erase _ _),← he']
      simpa [ρ,b] using hb' i hi
    intro c hc
    rw [← score_cast,← score_cast]
    exact Rat.cast_le.mpr (hbest c hc)

end ThinTrees.Site.Demand.Greedy
