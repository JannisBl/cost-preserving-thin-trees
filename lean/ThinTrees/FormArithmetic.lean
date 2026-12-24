module

public import ThinTrees.FormOracle

@[expose] public section
/-! # Rational tests and a bound on the least Taylor degree -/

noncomputable section
namespace ThinTrees.Form
open Matrix

variable {ι E F S : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype E]

theorem Taylor.rational {H : Matrix ι ι ℝ} (hH : IsRationalMatrix H)
    {t : ℝ} (ht : RationalValue t) (a : ℕ) :
    IsRationalMatrix (Taylor.partialExp H t a) := by
  unfold Taylor.partialExp
  exact IsRationalMatrix.sum fun k _ =>
    ((hH.add (IsRationalMatrix.one.smul ht)).pow k).smul (RationalValue.nat _).inv

omit [DecidableEq ι] [DecidableEq E] in
theorem normalized_rational {X : Big ι E} (hX : IsRationalMatrix X) (k : Option E) :
    IsRationalMatrix (normalized X k) := by
  have h : IsRationalMatrix (X.blockDiag k) := fun i j => hX (i,k) (j,k)
  exact h.smul hX.trace.inv

variable {P : E → Matrix ι ι ℝ} {γ B R : ℝ} {groups : F → Finset E}
  {vec : S → ι → ℝ} {A : S → ℝ}

theorem Valid.response_rational {L : Matrix ι ι ℝ} {p : E → ℝ}
    (h : Valid P γ B R groups vec A L p)
    (hP : ∀ e, IsRationalMatrix (P e)) (hγ : RationalValue γ) :
    IsRationalMatrix (response P γ L p) := by
  have hb (k : Option E) : IsRationalMatrix (block P γ L p k) := by
    cases k with
    | none => exact h.grid.rational (denominator_pos _)
    | some e => exact (h.grid.rational (denominator_pos _)).sub ((hP e).smul
        (hγ.mul (RationalValue.one.sub ((h.integral e).rational (by decide)))))
  intro i j
  rw [response, blockDiagonal_apply]
  split
  · exact hb _ _ _
  · exact RationalValue.zero

/-- A prefix of valid responses contains all the information needed to verify
that the next oracle input consists of rational positive-test coordinates. -/
theorem rational_test {L : ℕ → Matrix ι ι ℝ} {p : ℕ → E → ℝ} {μ : ℝ}
    (hP : ∀ e, IsRationalMatrix (P e)) (hγ : RationalValue γ)
    (hμ : RationalValue μ) (hR : RationalValue R) (j T a : ℕ)
    (h : ∀ i < j, Valid P γ B R groups vec A (L i) (p i)) :
    let H := state (fun i => response P γ (L i) (p i)) (μ/R/4) R j
    ∀ k, IsRationalMatrix (normalized (Taylor.partialExp H (μ/R/4*T) a) k) := by
  have hη := (hμ.div hR).div (show RationalValue 4 from ⟨4,by norm_num⟩)
  have hneg : RationalValue (-(μ/R/4/R)) := by
    simpa using RationalValue.zero.sub (hη.div hR)
  have hH : IsRationalMatrix (state (fun i => response P γ (L i) (p i)) (μ/R/4) R j) := by
    unfold state
    exact (IsRationalMatrix.sum fun i hi =>
      (h i (Finset.mem_range.mp hi)).response_rational hP hγ).smul hneg
  exact normalized_rational (Taylor.rational hH (hη.mul (RationalValue.nat _)) a)

variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}

theorem budget_rational (T : Pack G x t) : RationalValue (budget T) := by
  rw [budget, size_trees]
  refine ⟨(100 * (1 + ((n:ℚ)+1) + t*n))^12, ?_⟩
  push_cast
  rfl

theorem margin_rational (n : ℕ) : RationalValue (margin n) :=
  ⟨1 / (10 * ((n:ℚ)+1)^2),by simp [margin]⟩

/-- The logarithmic test in the Taylor degree choice can use integer doubling. -/
theorem Taylor.term_bound (t : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ a, Sufficient t ρ a ∧ (∀ m, Sufficient t ρ m → a ≤ m) ∧
      a ≤ max 1 (max ⌈12*t⌉₊ (Nat.clog 2 ⌈32/ρ⌉₊)) := by
  obtain ⟨a,ha,hmin⟩ := least_terms t hρ
  refine ⟨a,ha,hmin,hmin _ ⟨by omega, (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega)),?_⟩⟩
  let b := max 1 (max ⌈12*t⌉₊ (Nat.clog 2 ⌈32/ρ⌉₊))
  have h : ⌈32/ρ⌉₊ ≤ 2^b := (Nat.le_pow_clog (by decide : 1 < 2) _).trans
    (Nat.pow_le_pow_right (by decide) (by unfold b; omega))
  have hu : 32/ρ ≤ (2:ℝ)^b := (Nat.le_ceil _).trans (by exact_mod_cast h)
  change (1/2:ℝ)^b ≤ ρ/32
  rw [one_div,inv_pow]
  field_simp at hu ⊢
  linarith

end ThinTrees.Form
