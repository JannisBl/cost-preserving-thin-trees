module

public import Mathlib

@[expose] public section

/-! # Fixing the order of centers by conditional expectation

Each term is determined by the first member of its eligibility set.
Before any of those centers is fixed the contribution is their mean.
Afterward the contribution is known. The next center minimizes the
sum of the new means and determined contributions over unresolved
terms. This costs at most d choices per step for an order of d sites.
-/

noncomputable section
namespace ThinTrees.Site.Demand.Greedy
open Finset

variable {d : ℕ} {ι : Type} (I : Finset ι) (E : ι → Finset (Fin d)) (w : ι → Fin d → ℝ)

def pending (S : Finset (Fin d)) := I.filter fun i ↦ E i ⊆ S

def potential (S : Finset (Fin d)) := ∑ i ∈ pending I E S, (E i).expect (w i)

def after (S : Finset (Fin d)) (a : Fin d) :=
  ∑ i ∈ pending I E S, if a ∈ E i then w i a else (E i).expect (w i)

/-- Only terms not fixed by the preceding prefix enter this comparison. -/
inductive Picks (π : Equiv.Perm (Fin d)) : Finset (Fin d) → Prop
  | done : Picks π ∅
  | step {S : Finset (Fin d)} (a : Fin d) (ha : a ∈ S)
      (first : ∀ b ∈ S, π a ≤ π b)
      (best : ∀ b ∈ S, after I E w S a ≤ after I E w S b)
      (tail : Picks π (S.erase a)) : Picks π S

lemma average (S : Finset (Fin d)) :
    ∑ a ∈ S, after I E w S a = S.card * potential I E w S := by
  unfold after potential
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro i hi
  have hs := (mem_filter.mp hi).2
  rw [sum_ite,filter_mem_eq_inter,inter_eq_right.mpr hs,
    show (S.filter fun a ↦ a ∉ E i) = S \ E i by ext; simp,sum_const,
    ← card_smul_expect (E i) (w i),nsmul_eq_mul,nsmul_eq_mul,
    card_sdiff_of_subset hs, Nat.cast_sub (card_le_card hs)]
  ring

lemma improving {S : Finset (Fin d)} {a : Fin d} (ha : a ∈ S)
    (hbest : ∀ b ∈ S, after I E w S a ≤ after I E w S b) :
    after I E w S a ≤ potential I E w S := by
  have hh := sum_le_sum (s := S) hbest
  rw [sum_const,nsmul_eq_mul,average] at hh
  exact le_of_mul_le_mul_left hh (Nat.cast_pos.mpr (card_pos.mpr ⟨a,ha⟩))

/-- Fix a minimizing center and move it to the first available position.
All earlier positions remain unchanged in the recursive call. -/
lemma pick (S : Finset (Fin d)) (π : Equiv.Perm (Fin d)) :
    ∃ σ, Picks I E w σ S ∧ ∀ c ∉ S, σ c = π c := by
  induction S using strongInductionOn generalizing π with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · subst S
      exact ⟨π,.done,by simp⟩
    obtain ⟨a,ha,hbest⟩ := exists_min_image S (after I E w S) h
    obtain ⟨b,hb,hb'⟩ := exists_min_image S π h
    let ρ := π * Equiv.swap a b
    have he (i) (hi : i ∉ S) : ρ i = π i := by
      have h₁ : i ≠ a := fun h ↦ hi (h.symm ▸ ha)
      have h₂ : i ≠ b := fun h ↦ hi (h.symm ▸ hb)
      simp [ρ,Equiv.swap_apply_def,h₁,h₂]
    obtain ⟨σ,hσ,hfix⟩ := ih _ (erase_ssubset ha) ρ
    have hm (c) (hc : c ∈ S) : ∃ i ∈ S, π i = σ c := by
      let i := π.symm (σ c)
      have hi : π i = σ c := π.apply_symm_apply _
      refine ⟨i,?_,hi⟩
      by_contra h
      have hh := hfix i (fun h' ↦ h ((erase_subset _ _) h'))
      rw [he i h,hi] at hh
      exact h (σ.injective hh ▸ hc)
    refine ⟨σ,.step a ha ?_ hbest hσ,fun i hi ↦ (hfix i
      (fun h' ↦ hi ((erase_subset _ _) h'))).trans (he i hi)⟩
    intro c hc
    obtain ⟨i,hi,he'⟩ := hm c hc
    rw [hfix a (notMem_erase _ _),← he']
    simpa [ρ] using hb' i hi

variable {I E w}

lemma Picks.bound {S} {π : Equiv.Perm (Fin d)} (h : Picks I E w π S)
    (bad : ι → ℝ) (hzero : ∀ i ∈ I, E i = ∅ → bad i ≤ 0)
    (hle : ∀ i ∈ I, ∀ a ∈ E i, (∀ b ∈ E i, π a ≤ π b) → bad i ≤ w i a) :
    ∑ i ∈ pending I E S, bad i ≤ potential I E w S := by
  induction h with
  | done =>
    apply sum_le_sum
    intro i hi
    obtain ⟨hi,h0⟩ := mem_filter.mp hi
    have he := subset_empty.mp h0
    simpa [he] using hzero i hi he
  | @step S a ha hfirst hbest tail ih =>
    have he : pending I E (S.erase a) = (pending I E S).filter (fun i ↦ a ∉ E i) := by
      ext i
      simp only [pending,mem_filter,Finset.subset_iff,mem_erase]
      grind
    refine le_trans ?_ (improving I E w ha hbest)
    unfold after
    unfold potential at ih
    rw [he] at ih
    rw [sum_ite,← sum_filter_add_sum_filter_not _ (fun i ↦ a ∈ E i) bad]
    refine add_le_add (sum_le_sum ?_) ih
    intro i hi
    obtain ⟨hi,hai⟩ := mem_filter.mp hi
    obtain ⟨hi,hsub⟩ := mem_filter.mp hi
    exact hle i hi a hai (fun b hb ↦ hfirst _ (hsub hb))

end ThinTrees.Site.Demand.Greedy
