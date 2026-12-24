module

public import ThinTrees.FormAverage
public import ThinTrees.RationalForm
public import ThinTrees.FormDescent

@[expose] public section

/-! # Lemma 2.1, from the response estimates to a global auxiliary form

The hypotheses on the input sequence are the per-round guarantees of the
response construction. The eigenvalue margin and the exceptional records
are derived together for the same sequence.
-/

noncomputable section
namespace ThinTrees.Form

open Matrix

variable {ι E F S : Type*} [DecidableEq ι] [Fintype ι] [Nonempty ι]

/-- The potential starts at log d. T steps suffice for a half-μ margin. -/
theorem response_margin {M : ℕ → Matrix ι ι ℝ} {T : ℕ} {ρ R : ℝ} (hρ : 0 < ρ)
    (hR : 0 < R) (ht : 16 * (Fintype.card ι : ℝ) ≤ T * ρ^2)
    (hs : ∀ j < T, (M j).IsHermitian)
    (hnorm : ∀ j < T, (1 - (R⁻¹ • M j)^2).PosSemidef)
    (hpay : ∀ j < T, 15*ρ/16 ≤ payoff (state M (ρ/4) R j) (R⁻¹ • M j)) :
    ((∑ j ∈ Finset.range T, M j) - ((ρ*R)*T/2) • (1 : Matrix ι ι ℝ)).PosSemidef := by
  have hh (j : ℕ) (hj : j ≤ T) : (state M (ρ/4) R j).IsHermitian := by
    unfold state
    apply Matrix.IsHermitian.smul _ (star_trivial _)
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl (fun k hk => (hs k ((Finset.mem_range.mp hk).trans_le hj)).eq)
  apply telescoping hρ hR ht (hh T le_rfl)
  intro j hj
  rw [state_next]
  exact descent (hh j hj.le) ((hs j hj).smul (star_trivial _)) (hnorm j hj) hρ (hpay j hj)

variable [DecidableEq E] [Fintype E]

/-- Given symmetric responses satisfying the norm and payoff estimates of
Section 2.6, return the global form and the retained records. The last bound
counts losses separately in each quotient. -/
theorem auxiliary {T : ℕ} {P : E → Matrix ι ι ℝ} (hP : ∀ e, (P e).PosSemidef)
    {γ B ρ R : ℝ} (hγ : 0 ≤ γ) (hρ : 0 < ρ) (hR : 0 < R)
    (ht : 16 * (Fintype.card (ι × Option E) : ℝ) ≤ T * ρ^2)
    (L : ℕ → Matrix ι ι ℝ) (p : ℕ → E → ℝ)
    (groups : F → Finset E) (vec : S → ι → ℝ) (A : S → ℝ)
    (hrat : ∀ j < T, IsRationalMatrix (L j))
    (hs : ∀ j < T, (L j).IsHermitian)
    (hn : ∀ j < T, ∀ e, 0 ≤ p j e)
    (hB : ∀ j < T, ∀ f, (∑ e ∈ groups f, p j e) ≤ B)
    (hcut : ∀ j < T, ∀ s, vec s ⬝ᵥ (L j) *ᵥ vec s ≤ 22 * A s)
    (hnorm : ∀ j < T, (1 - (R⁻¹ • response P γ (L j) (p j))^2).PosSemidef)
    (hpay : ∀ j < T, 15*ρ/16 ≤ payoff
      (state (fun k => response P γ (L k) (p k)) (ρ/4) R j)
      (R⁻¹ • response P γ (L j) (p j))) :
    ∃ L' : Matrix ι ι ℝ, ∃ kept : Finset E,
      L' = mean T L ∧ kept = Finset.univ.filter (fun e => deficit T p e ≤ 1/2) ∧
      IsRationalMatrix L' ∧ L'.PosSemidef ∧ (∀ s, vec s ⬝ᵥ L' *ᵥ vec s ≤ 22*A s) ∧
      (∀ e ∈ kept, (L' - (γ / 2) • P e).PosSemidef) ∧
      ∀ f, (((groups f) \ kept).card : ℝ) ≤ 2*B := by
  have hT : 0 < T := by
    by_contra! h
    have hp : 0 < (Fintype.card (ι × Option E) : ℝ) := by positivity
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, zero_mul] at ht
    linarith only [hp, ht]
  have h := response_margin (M := fun j => response P γ (L j) (p j)) hρ hR ht
    (fun j hj => response_hermitian hP (hs j hj) γ (p j)) hnorm hpay
  have hp := h.add (Matrix.PosSemidef.one.smul (by positivity : (0:ℝ) ≤ ρ*R*T/2))
  rw [sub_add_cancel] at hp
  exact extract T hT hP hγ L p groups vec A hrat hn hB hcut hp

end ThinTrees.Form
