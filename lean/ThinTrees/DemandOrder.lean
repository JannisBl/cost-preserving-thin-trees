module

public import ThinTrees.DemandHarmonic

@[expose] public section

/-! # The first eligible center in a uniform random order -/

noncomputable section
namespace ThinTrees.Site.Demand
open Finset

variable {d : ℕ}

def Wins (E : Finset (Fin d)) (π : Equiv.Perm (Fin d)) (c : Fin d) :=
  c ∈ E ∧ ∀ b ∈ E, π c ≤ π b

instance (E : Finset (Fin d)) (π : Equiv.Perm (Fin d)) (c) : Decidable (Wins E π c) := by
  unfold Wins
  infer_instance

lemma Wins.unique {E : Finset (Fin d)} {π : Equiv.Perm (Fin d)} {c b : Fin d}
    (h : Wins E π c) (h' : Wins E π b) : c = b :=
  π.injective (le_antisymm (h.2 _ h'.1) (h'.2 _ h.1))

lemma winner {E : Finset (Fin d)} (he : E.Nonempty) (π : Equiv.Perm (Fin d)) :
    ∃ c, Wins E π c := exists_min_image E π he

def chance (E : Finset (Fin d)) (c : Fin d) :=
  univ.expect fun π ↦ if Wins E π c then (1:ℝ) else 0

lemma chance_eq {E : Finset (Fin d)} {a b : Fin d} (ha : a ∈ E) (hb : b ∈ E) :
    chance E a = chance E b := by
  let σ := Equiv.swap a b
  have hm (c) (hc : c ∈ E) : σ c ∈ E := by
    unfold σ
    rw [Equiv.swap_apply_def]
    split_ifs <;> assumption
  refine Fintype.expect_equiv (Equiv.mulRight σ) _ _ fun π ↦ ?_
  change (if Wins E π a then (1:ℝ) else 0) = if Wins E (π * σ) b then 1 else 0
  have h : Wins E π a ↔ Wins E (π * σ) b := by
    simp only [Wins,ha,hb,true_and,Equiv.Perm.mul_apply]
    rw [show σ b = a from Equiv.swap_apply_right _ _]
    refine ⟨fun h c hc ↦ h _ (hm _ hc),fun h c hc ↦ ?_⟩
    simpa [σ] using h _ (hm _ hc)
  simp only [h]

lemma chance_uniform {E : Finset (Fin d)} {c : Fin d} (hc : c ∈ E) :
    chance E c = 1 / (E.card:ℝ) := by
  have he : E.Nonempty := ⟨_,hc⟩
  have hpos : (0:ℝ) < E.card := by exact_mod_cast card_pos.mpr he
  have hs (π) : ∑ b ∈ E, (if Wins E π b then (1:ℝ) else 0) = 1 := by
    obtain ⟨a,ha⟩ := winner he π
    refine (sum_eq_single a ?_ (fun hn ↦ (hn ha.1).elim)).trans (ite_eq_left ha)
    intro b _ hne
    exact ite_eq_right fun hb ↦ hne (hb.unique ha)
  rw [eq_div_iff hpos.ne',mul_comm, ← nsmul_eq_mul, ← sum_const]
  calc
    _ = ∑ b ∈ E, chance E b := sum_congr rfl fun b hb ↦ chance_eq hc hb
    _ = 1 := by
      simp only [chance, ← expect_sum_comm, hs, expect_const univ_nonempty]

structure Window (d : ℕ) where
  start : Fin d → ℝ
  lower : Fin d → ℝ
  upper : Fin d → ℝ

namespace Window

variable (W : Window d) (C : Finset (Fin d))

def eligible (r : ℝ) := C.filter fun c ↦ W.start c ≤ r

def charge (r : ℝ) := ∑ c ∈ C, (Set.Icc (W.lower c) (W.upper c)).indicator
  (fun _ ↦ 1 / (index C W.start c : ℝ)) r

lemma charge_nonneg (r : ℝ) : 0 ≤ W.charge C r := by
  refine sum_nonneg fun c _ ↦ ?_
  rw [Set.indicator]
  split <;> positivity

lemma estimate (r : ℝ) (bad : Equiv.Perm (Fin d) → Prop) [DecidablePred bad]
    (h : ∀ π, bad π → ∃ c, Wins (W.eligible C r) π c ∧ r ∈ Set.Icc (W.lower c) (W.upper c)) :
    (univ.expect fun π ↦ if bad π then (1:ℝ) else 0) ≤ W.charge C r := by
  let E := W.eligible C r
  let loss := fun (π : Equiv.Perm (Fin d)) (c : Fin d) ↦
    if r ∈ Set.Icc (W.lower c) (W.upper c) then (if Wins E π c then (1:ℝ) else 0) else 0
  have help (π c) : 0 ≤ loss π c := by unfold loss; split_ifs <;> norm_num
  calc
    _ ≤ univ.expect (fun π ↦ ∑ c ∈ C, loss π c) := by
      apply expect_le_expect
      intro π _
      split
      · rename_i hb
        obtain ⟨c,hc,hr⟩ := h π hb
        refine le_trans ?_ (single_le_sum (f := loss π) (fun i _ ↦ help _ _) (mem_filter.mp hc.1).1)
        simp only [loss,ite_eq_left hr,ite_eq_left (show Wins E π c from hc),le_refl]
      exact sum_nonneg fun c _ ↦ help _ _
    _ ≤ _ := by
      rw [expect_sum_comm]
      refine sum_le_sum fun c hc ↦ ?_
      by_cases hr : r ∈ Set.Icc (W.lower c) (W.upper c)
      · simp only [Set.indicator_of_mem hr,loss,ite_eq_left hr]
        by_cases he : c ∈ E
        · change chance E c ≤ _
          rw [chance_uniform he]
          refine one_div_le_one_div_of_le (by exact_mod_cast index_pos W.start hc) ?_
          apply Nat.cast_le.mpr
          refine card_le_card fun i hi ↦ ?_
          obtain ⟨hi,hle⟩ := mem_filter.mp hi
          exact mem_filter.mpr ⟨hi,hle.trans (mem_filter.mp he).2⟩
        simp [Wins,he]
      simp only [loss,ite_eq_right hr,Set.indicator_of_notMem hr,expect_const univ_nonempty,le_refl]

end Window
end ThinTrees.Site.Demand
