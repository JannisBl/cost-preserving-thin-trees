module

public import ThinTrees.DenseBasic

@[expose] public section

/-! # Number and size of LP calls for an optimal basic solution

The initial call and exactly one further call per coordinate suffice.
The dimensions and coefficient widths in those calls have the same
bound even for infeasible instances. Earlier outputs enter the next
matrix only through Boolean tests of rational equalities.
-/

noncomputable section
namespace ThinTrees.DenseLP
open Matrix DenseLP.Active

variable {I J : Type} [Fintype I] [Fintype J] {f : ℕ → ℕ}
    {A : Matrix I J ℚ} {b : I → ℚ} {c : J → ℚ} {s : ℕ}

structure Fits (A : Matrix I J ℚ) (b : I → ℚ) (c : J → ℚ) (s : ℕ) : Prop where
  rows : Fintype.card I ≤ s
  cols : Fintype.card J ≤ s
  entries : ∀ i j, width (A i j) ≤ s
  bounds : ∀ i, width (b i) ≤ s
  prices : ∀ j, width (c j) ≤ s

lemma Fits.result (h : Fits A b c s) (S : Solver f) :
    (∀ j, width ((S.run A b c).1 j) ≤ f s) ∧ (∀ i, width ((S.run A b c).2 i) ≤ f s) :=
  S.width A b c s h.rows h.cols h.entries h.bounds h.prices

private lemma neg_width (x : ℚ) : width (-x) = width x := by simp [width]

lemma Fits.first (h : Fits A b c s) : Fits A b (-c) (s+s+1) := by
  have hs : s ≤ s+s+1 := by omega
  exact ⟨h.rows.trans hs,h.cols.trans hs,fun i j => (h.entries i j).trans hs,
    fun i => (h.bounds i).trans hs,fun j => by rw [Pi.neg_apply,neg_width]; exact (h.prices j).trans hs⟩

variable [DecidableEq J]

lemma Fits.step (h : Fits A b c s) (z : J → ℚ) (j : J) :
    Fits (extend A b z) (right A b z) (-coord j) (s+s+1) := by
  have hs : s ≤ s+s+1 := by omega
  refine ⟨?_,h.cols.trans hs,?_,?_,?_⟩
  · rw [Fintype.card_sum]
    exact (Nat.add_le_add h.rows h.rows).trans (Nat.le_succ _)
  · rintro (i|i) k
    · exact (h.entries i k).trans hs
    rw [extra]
    split <;> simpa only [Pi.neg_apply,neg_width] using (h.entries i k).trans hs
  · rintro (i|i)
    · exact (h.bounds i).trans hs
    rw [right,Sum.elim_inr]
    split <;> simpa only [neg_width] using (h.bounds i).trans hs
  intro k
  rw [Pi.neg_apply,neg_width]
  refine le_trans ?_ (Nat.succ_le_succ (Nat.zero_le (s+s)))
  unfold coord
  split <;> decide

namespace Solver
variable (S : Solver f) (A : Matrix I J ℚ) (b : I → ℚ) (c : J → ℚ)

/-- State after the primary optimization and the first `k` coordinates. -/
def stage (k : ℕ) :=
  walk A b S (S.run A b (-c)).1 ((order J).take k)

lemma stage_zero : S.stage A b c 0 = (S.run A b (-c)).1 := rfl

lemma stage_succ (i : Fin (Fintype.card J)) :
    S.stage A b c (i.val+1) =
      nextPoint A b S (S.stage A b c i.val) ((Fintype.equivFin J).symm i) := by
  have last (z : J → ℚ) (l : List J) (j : J) :
      walk A b S z (l ++ [j]) = nextPoint A b S (walk A b S z l) j := by
    induction l generalizing z with
    | nil => rfl
    | cons k l ih => exact ih _
  have hi : i.val < (order J).length := by rw [order_length]; exact i.isLt
  unfold stage
  rw [List.take_succ_eq_append_getElem hi,last]
  simp [order]

lemma stage_last : S.stage A b c (Fintype.card J) = S.basic A b c := by
  unfold stage basic
  rw [List.take_of_length_le (le_of_eq order_length)]

theorem stage_width (h : Fits A b c s) (k : ℕ) (hk : k ≤ Fintype.card J) :
    ∀ j, DenseLP.width (S.stage A b c k j) ≤ f (s+s+1) := by
  cases k with
  | zero =>
    rw [stage_zero]
    exact (h.first.result S).1
  | succ k =>
    let i : Fin (Fintype.card J) := ⟨k,hk⟩
    rw [S.stage_succ A b c i]
    exact ((h.step (S.stage A b c k) ((Fintype.equivFin J).symm i)).result S).1

theorem basic_width (s : ℕ) (hi : Fintype.card I ≤ s) (hj : Fintype.card J ≤ s)
    (ha : ∀ i j, DenseLP.width (A i j) ≤ s) (hb : ∀ i, DenseLP.width (b i) ≤ s)
    (hc : ∀ j, DenseLP.width (c j) ≤ s) :
    ∀ j, DenseLP.width (S.basic A b c j) ≤ f (s+s+1) := by
  rw [← stage_last]
  exact S.stage_width A b c ⟨hi,hj,ha,hb,hc⟩ _ le_rfl

theorem basic_poly (hf : Time.Poly f) : Time.Poly (fun s => f (s+s+1)) :=
  hf.comp (.add (.add .id .id) (.const 1))

end Solver
end ThinTrees.DenseLP
