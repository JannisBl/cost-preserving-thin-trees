module

public import Mathlib

@[expose] public section

/-! # Section 2.5. Marked records, cut tests and the sum of pair forms -/

noncomputable section
namespace ThinTrees.Marked

variable {I F V : Type}

/-- The mark type I counts incidences, so the two possible marks at a record
receive distinct labels. All labels retain their original endpoints. -/
structure Instance (I F V : Type) where
  x : I → V
  y : I → V
  color : I → F
  r : I → ℝ
  d : V → V → ℝ
  A : (V → Bool) → ℝ
  D : ℝ
  κ : ℝ

def cut (s : V → Bool) (u v : V) : ℝ := if s u ≠ s v then 1 else 0

namespace Instance

variable (M : Instance I F V)

def term (f : V → V → ℝ) (i j : I) : ℝ :=
  f (M.x i) (M.x j) - f (M.x i) (M.y i) - f (M.x j) (M.y j)

def form [Fintype I] (z : I → I → ℝ) (f : V → V → ℝ) : ℝ :=
  ∑ i, ∑ j, z i j * M.term f i j

def fiber [Fintype I] [DecidableEq F] (f : F) : Finset I :=
  Finset.univ.filter (fun i => M.color i = f)

def maximum [Fintype I] [DecidableEq F] (f : F) : ℝ :=
  if h : (M.fiber f).Nonempty then (M.fiber f).sup' h M.r else 0

def W [Fintype I] [Fintype F] [DecidableEq F] : ℝ := ∑ f, M.maximum f

def opp (s : V → Bool) (i j : I) : Prop :=
  s (M.x i) = s (M.y i) ∧ s (M.x j) = s (M.y j) ∧ s (M.x i) ≠ s (M.x j)

instance (s : V → Bool) (i j : I) : Decidable (M.opp s i j) := by unfold opp; infer_instance

def coefficient (k : ℕ) : ℝ := M.κ / ⌈Real.sqrt k⌉₊

/-- `pairs` is (adaptive-matching-certificate). It is used only with distinct
mark labels on both sides of the matching. `branch` represents the two sums in
(branch), with the factor t absorbed into the second budget. -/
structure PairTests [Fintype F] : Prop where
  branch : ∃ (j m : F → (V → Bool) → ℝ),
    (∀ s, ∑ f, j f s ≤ M.A s) ∧ (∀ s, ∑ f, m f s ≤ 4 * M.A s) ∧
    (∀ f s, 0 ≤ j f s + 5 * m f s) ∧
    ∀ (f : F) (S : Finset I) (g : I → I), S.Nonempty →
      (∀ i ∈ S, M.color i = f ∧ M.color (g i) = f ∧ g i ∉ S) →
      Set.InjOn g ↑S → ∀ s, M.coefficient S.card *
        (∑ i ∈ S, if M.opp s i (g i) then (1:ℝ) else 0) ≤ j f s + 5 * m f s

def ball (v : V) (a : ℝ) (u : V) : Bool := decide (M.d v u ≤ a)

def whole [Fintype I] [DecidableEq F] (f : F) (s : V → Bool) (b : Bool) : Finset I :=
  (M.fiber f).filter fun i => s (M.x i) = b ∧ s (M.y i) = b

def minority [Fintype I] [DecidableEq F] (f : F) (s : V → Bool) : ℕ :=
  min (M.whole f s true).card (M.whole f s false).card

/-- The ball test from Section 2.3, on every vertex-centred closed ball. -/
def BallTests [Fintype I] [Fintype F] [DecidableEq F] (C₀ : ℝ) : Prop :=
  ∀ (v : V) (a : ℝ), 0 ≤ a →
    (∑ f, Real.sqrt (M.minority f (M.ball v a))) ≤ C₀ * M.A (M.ball v a) / M.κ

structure Geometry : Prop where
  κ_pos : 0 < M.κ
  nonneg (u v : V) : 0 ≤ M.d u v
  diag (u : V) : M.d u u = 0
  symm (u v : V) : M.d u v = M.d v u
  tri (u v w : V) : M.d u w ≤ M.d u v + M.d v w
  dyadic (i : I) : ∃ k : ℤ, M.r i = 2 ^ k
  short (i : I) : M.d (M.x i) (M.y i) ≤ 4 * M.r i
  separated (i j : I) : i ≠ j → M.r i = M.r j → 900 * M.r i < M.d (M.x i) (M.x j)
  D_nonneg : 0 ≤ M.D

/-- The pair-test response, expressed in a form that can be evaluated on metrics
or on quadratic forms. -/
structure Certificate [Fintype I] (z : I → I → ℝ) : Prop where
  nn (i j : I) : 0 ≤ z i j
  row (i : I) : ∑ j, z i j ≤ M.κ
  cuts (s : V → Bool) : M.form z (cut s) ≤ 21 * M.A s
  gain : 0 ≤ M.form z M.d
  scale (i j : I) : z i j = 0 ∨ ∃ k : ℕ, k ≤ Fintype.card I ∧ z i j = M.coefficient k

variable {M}

theorem Geometry.r_pos (h : M.Geometry) (i : I) : 0 < M.r i := by
  obtain ⟨k, hk⟩ := h.dyadic i
  rw [hk]
  positivity

theorem Geometry.coeff_nn (h : M.Geometry) (k : ℕ) : 0 ≤ M.coefficient k :=
  div_nonneg h.κ_pos.le (Nat.cast_nonneg _)

theorem Geometry.coeff_le (h : M.Geometry) (k : ℕ) : M.coefficient k ≤ M.κ := by
  unfold coefficient
  rcases Nat.eq_zero_or_pos ⌈Real.sqrt k⌉₊ with he | hp
  · simpa [he] using h.κ_pos.le
  exact div_le_self h.κ_pos.le (by exact_mod_cast hp)

theorem term_cut (M : Instance I F V) (s : V → Bool) (i j : I) :
    M.term (cut s) i j ≤ if M.opp s i j then (1:ℝ) else 0 := by
  unfold term cut opp
  split_ifs <;> first | (norm_num; done) | grind

end Instance
end ThinTrees.Marked
