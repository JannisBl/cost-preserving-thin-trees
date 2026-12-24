module

public import ThinTrees.UnionRank

@[expose] public section
/-! # Assigning the copies and extracting the bases -/

noncomputable section
namespace ThinTrees.UnionRank
open Finset
variable {m b r : ℕ} {B : Set (Finset (Fin m))} {c : Fin m → ℕ}
  {U : Fin b → Finset (Fin m)} {e : Fin m} {S : Finset (Fin m)}

def push (U : Fin b → Finset (Fin m)) (i : Fin b) (e : Fin m) :=
  Function.update U i (insert e (U i))

def takeOne (c : Fin m → ℕ) (e : Fin m) := Function.update c e (c e - 1)

theorem transfer_sum {α β : Type} [DecidableEq α] [Fintype α] (f : α → β → ℕ)
    (v : α → β) (i : α) (z : β) :
    (∑ j, f j (Function.update v i z j)) + f i (v i) =
      (∑ j, f j (v j)) + f i z := by
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase univ (fun j => f j (v j)) (mem_univ i)]
  have h : (∑ j ∈ univ.erase i, f j (Function.update v i z j)) = ∑ j ∈ univ.erase i, f j (v j) :=
    sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [h, Function.update_self]
  omega

theorem transfer_to {z : ℕ} (hb : B.Nonempty) (hx : HasExchange B) (hg : AtLeast B U c z)
    (hpos : 0 < b) (he : 0 < c e) :
    ∃ i, AtLeast B (push U i e) (takeOne c e) z := by
  obtain ⟨i,hi⟩ := choose_index_for hb hx hg hpos he
  refine ⟨i,fun S => ?_⟩
  have h₁ : total B (push U i e) S + baseRank B (U i ∪ S) =
      total B U S + baseRank B (insert e (U i ∪ S)) := by
    simpa only [total,push,insert_union] using
      transfer_sum (fun _ : Fin b => fun A => baseRank B (A ∪ S)) U i (insert e (U i))
  have h₂ : outside (takeOne c e) S + (if e ∈ S then 0 else c e) =
      outside c S + (if e ∈ S then 0 else c e-1) :=
    transfer_sum (fun j a => if j ∈ S then 0 else a) c e (c e - 1)
  have hm : baseRank B (U i ∪ S) ≤ baseRank B (insert e (U i ∪ S)) :=
    mono hb (subset_insert _ _)
  have h := hg S
  by_cases hs : e ∈ S
  · simp only [hs,ite_true] at h₂
    unfold value at *
    omega
  · simp only [hs,ite_false] at h₂
    rcases h.eq_or_lt with h|h
    · have := hi S hs h.symm
      unfold value at *
      omega
    · unfold value at *
      omega

theorem transfer (hb : B.Nonempty) (hx : HasExchange B) (hg : Good B U c r)
    (hpos : 0 < b) (he : 0 < c e) :
    ∃ i, Good B (push U i e) (takeOne c e) r :=
  transfer_to (z := b*r) hb hx hg hpos he

theorem use_bound (U : Fin b → Finset (Fin m)) (i : Fin b) (d : Fin m)
    (he : 0 < c e) :
    (∑ j, mark (push U i e j) d) + takeOne c e d ≤ (∑ j, mark (U j) d) + c d := by
  have h := transfer_sum (fun _ : Fin b => fun A => mark A d) U i (insert e (U i))
  unfold push takeOne
  by_cases hd : d = e
  · subst d
    rw [Function.update_self]
    rw [show mark (insert e (U i)) e = 1 by simp [mark]] at h
    omega
  · rw [Function.update_of_ne hd]
    rw [show mark (insert e (U i)) d = mark (U i) d by simp [mark,hd]] at h
    omega

theorem extract (hb : B.Nonempty) (hr : ∀ T ∈ B, T.card = r)
    (h : b*r ≤ total B U ∅) :
    ∃ V : Fin b → Finset (Fin m), (∀ i, V i ∈ B) ∧ ∀ i, V i ⊆ U i := by
  choose V hv he using fun i => baseRank_attained hb (U i)
  have he' : b*r ≤ ∑ i, (V i ∩ U i).card := by simpa [he,total] using h
  have hs (i) : (V i ∩ U i).card ≤ (V i).card := card_le_card inter_subset_left
  refine ⟨V,hv,fun i => ?_⟩
  have hi : (V i ∩ U i).card = (V i).card := by
    by_contra! hn
    have hl := sum_lt_sum (s := univ) (fun j _ => hs j) ⟨i,mem_univ _,lt_of_le_of_ne (hs i) hn⟩
    have hh : ∑ j, (V j).card = b*r := by simp [fun j => hr (V j) (hv j)]
    omega
  exact inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left hi.ge)

theorem assign (hb : B.Nonempty) (hx : HasExchange B) (hr : ∀ T ∈ B, T.card = r)
    (hpos : 0 < b) (U : Fin b → Finset (Fin m)) (c : Fin m → ℕ) (hg : Good B U c r) :
    ∃ V : Fin b → Finset (Fin m), (∀ i, V i ∈ B) ∧
      ∀ d, (∑ j, mark (V j) d) ≤ (∑ j, mark (U j) d) + c d := by
  by_cases h : ∃ e, 0 < c e
  · obtain ⟨e,he⟩ := h
    obtain ⟨i,hi⟩ := transfer hb hx hg hpos he
    have ht : ∑ d, takeOne c e d < ∑ d, c d := by
      have := transfer_sum (fun _ : Fin m => fun a => a) c e (c e - 1)
      unfold takeOne
      omega
    obtain ⟨V,hv,hc⟩ := assign hb hx hr hpos (push U i e) (takeOne c e) hi
    exact ⟨V,hv,fun d => (hc d).trans (use_bound U i d he)⟩
  · have hc (e) : c e = 0 := Nat.eq_zero_of_not_pos fun he => h ⟨e,he⟩
    obtain ⟨V,hv,hsub⟩ := extract hb hr (U := U) (by simpa [value,outside,hc] using hg ∅)
    refine ⟨V,hv,fun d => le_trans (sum_le_sum (fun j _ => ?_)) (Nat.le_add_right _ _)⟩
    by_cases hd : d ∈ V j
    · simp [mark,hd,hsub j hd]
    · simp [mark,hd]
termination_by ∑ e, c e

end ThinTrees.UnionRank
