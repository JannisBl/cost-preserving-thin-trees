module

public import ThinTrees.Threshold
public import ThinTrees.Choice

@[expose] public section

/-! # The primal deletion program (§3.1)
The matrix inequality is written in quadratic form. Translating every
coordinate by the value at the last position does not change any term,
so testing all potentials implements the grounded inequality. -/

noncomputable section
namespace ThinTrees

variable {m : ℕ}

def pathEnergy {α : Type} (x : α → ℝ) : List α → ℝ
  | [] | [_] => 0
  | a :: b :: u => (x a - x b)^2 + pathEnergy x (b :: u)

def bits {α : Type} (s : α → Bool) : α → ℝ := fun i => if s i then 1 else 0

theorem bit_disagreement {α : Type} (s : α → Bool) (a b : α) :
    (bits s a - bits s b)^2 = if s a ≠ s b then 1 else 0 := by
  unfold bits
  cases s a <;> cases s b <;> norm_num

theorem bit_energy {α : Type} (s : α → Bool) (w : List α) :
    pathEnergy (bits s) w = changes s w := by
  induction w with
  | nil => simp [pathEnergy, changes]
  | cons a w ih =>
    cases w with
    | nil => simp [pathEnergy, changes]
    | cons b w =>
      rw [pathEnergy, bit_disagreement, ih, changes]
      split <;> simp

abbrev Triple (m : ℕ) := Ends m × Ends m × Ends m

def triangleEnergy (x : Ends m → ℝ) (t : Triple m) :=
  (x t.1 - x t.2.1)^2 + (x t.2.1 - x t.2.2)^2 - (x t.1 - x t.2.2)^2

def symbolEnergy (v : EdgeVec m) (x : Ends m → ℝ) :=
  ∑ e, v e * (x (e,false) - x (e,true))^2

/-- All ordered triples may be used, since repeats have nonnegative
quadratic form. Their coefficients can be dropped when passing back to
the formulation on distinct triples. -/
def DeletionFeasible (O R : Finset (Fin m)) (l : List (Ends m)) (ε C : ℝ) (d : EdgeVec m) :=
  (∀ e, 0 ≤ d e) ∧ (∀ e, d e ≤ incidence R e) ∧
  ∃ a : Triple m → ℝ, (∀ t, 0 ≤ a t) ∧
    ∀ x : Ends m → ℝ,
      symbolEnergy (incidence R - d) x + (∑ t, a t * triangleEnergy x t)
        ≤ (1/2 + ε) * symbolEnergy (incidence O) x + C * pathEnergy x l

theorem bit_symbol (v : EdgeVec m) (s : Ends m → Bool) :
    symbolEnergy v (bits s) = ∑ i ∈ Separated s, v i := by
  simp [symbolEnergy, bit_disagreement, Separated, Finset.sum_filter]

theorem DeletionFeasible.cuts {O R : Finset (Fin m)} {l : List (Ends m)}
    {ε C : ℝ} {d : EdgeVec m} (h : DeletionFeasible O R l ε C d) (s : Ends m → Bool) :
    (∑ i ∈ Separated s, incidence R i) - (∑ i ∈ Separated s, d i) ≤
      (1/2 + ε) * (∑ i ∈ Separated s, incidence O i) + C * changes s l := by
  obtain ⟨_, _, a, ha, hx⟩ := h
  have ht (t : Triple m) : 0 ≤ triangleEnergy (bits s) t := by
    unfold triangleEnergy bits
    cases s t.1 <;> cases s t.2.1 <;> cases s t.2.2 <;> norm_num
  have he := (le_add_of_nonneg_right (Finset.sum_nonneg
    (fun t _ => mul_nonneg (ha t) (ht t)))).trans (hx (bits s))
  simpa only [bit_symbol, Pi.sub_apply, Finset.sum_sub_distrib, bit_energy] using he

theorem cost_incidence (p : EdgeVec m) (O : Finset (Fin m)) :
    cost p (incidence O) = ∑ i ∈ O, p i := by simp [cost, incidence]

end ThinTrees
