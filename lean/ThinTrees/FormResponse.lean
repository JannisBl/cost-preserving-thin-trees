module

public import ThinTrees.FormTaylor
public import ThinTrees.FormDenominator

@[expose] public section

/-! # From per-test responses to simultaneous cut and record bounds -/

noncomputable section
namespace ThinTrees.Form

open Matrix NormedSpace
open scoped MatrixOrder

variable {ι E F S : Type*} [DecidableEq ι] [Fintype ι] [Nonempty ι]
  [DecidableEq E] [Fintype E]

abbrev Big (ι E : Type*) := Matrix (ι × Option E) (ι × Option E) ℝ

/-- Exact normalized test blocks for the real-valued argument. -/
def ideal (H : Big ι E) (k : Option E) := (exp H).trace⁻¹ • (exp H).blockDiag k

structure Test (Q : Option E → Matrix ι ι ℝ) : Prop where
  psd (k : Option E) : (Q k).PosSemidef
  unit : (∑ k, (Q k).trace) = 1

theorem ideal_test {H : Big ι E} (h : H.IsHermitian) : Test (ideal H) where
  psd k := by
    have he : (exp H).PosSemidef := by
      let Z := (1 / 2 : ℝ) • H
      have hz : Z.IsHermitian := h.smul (star_trivial _)
      have hh := Matrix.posSemidef_self_mul_conjTranspose (exp Z)
      rw [hz.exp.eq, ← Matrix.exp_add_of_commute _ _ (Commute.refl Z),
        show Z + Z = H by unfold Z; module] at hh
      exact hh
    exact (he.submatrix (fun i => (i,k))).smul (inv_nonneg.mpr (trace_exp_pos h).le)
  unit := by
    simp only [ideal, trace_smul, smul_eq_mul, ← Finset.mul_sum]
    have ht : (∑ k, ((exp H).blockDiag k).trace) = (exp H).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.blockDiag_apply, Fintype.sum_prod_type]
      exact Finset.sum_comm
    rw [ht, inv_mul_cancel₀ (trace_exp_pos h).ne']

omit [Nonempty ι] [DecidableEq ι] in
theorem trace_block (X : Big ι E) (D : Option E → Matrix ι ι ℝ) :
    (X * blockDiagonal D).trace = ∑ k, (X.blockDiag k * D k).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.blockDiag_apply,
    Fintype.sum_prod_type, Matrix.blockDiagonal_apply, mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact Finset.sum_comm

omit [Nonempty ι] in
theorem ideal_payoff (H : Big ι E) (D : Option E → Matrix ι ι ℝ) (R : ℝ) :
    payoff H (R⁻¹ • blockDiagonal D) = R⁻¹ * (∑ k, (ideal H k * D k).trace) := by
  simp only [payoff, ideal, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    trace_block, ← Finset.mul_sum]
  ring

/-- Diagonal blocks of the trace normalization. In each round X is the
shifted Taylor sum, computed using only additions, products and division. -/
def normalized (X : Big ι E) (k : Option E) := X.trace⁻¹ • X.blockDiag k

omit [Nonempty ι] [DecidableEq ι] [DecidableEq E] in
theorem normalized_test {X : Big ι E} (h : X.PosSemidef) (ht : 0 < X.trace) :
    Test (normalized X) where
  psd k := (h.submatrix (fun i => (i,k))).smul (inv_nonneg.mpr ht.le)
  unit := by
    simp only [normalized, trace_smul, smul_eq_mul, ← Finset.mul_sum]
    have he : (∑ k, (X.blockDiag k).trace) = X.trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.blockDiag_apply, Fintype.sum_prod_type]
      exact Finset.sum_comm
    rw [he, inv_mul_cancel₀ ht.ne']

omit [Nonempty ι] [DecidableEq ι] in
theorem normalized_payoff (X : Big ι E) (D : Option E → Matrix ι ι ℝ) (R : ℝ) :
    (X * (R⁻¹ • blockDiagonal D)).trace / X.trace =
      R⁻¹ * (∑ k, (normalized X k * D k).trace) := by
  simp only [normalized, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    trace_block, ← Finset.mul_sum]
  ring

/-- The two sums of block prices in the matrix responses paragraph. -/
def price (P : E → Matrix ι ι ℝ) (γ : ℝ) (Q : Option E → Matrix ι ι ℝ) (e : E) :=
  γ * (Q (some e) * P e).trace

def totalTest (Q : Option E → Matrix ι ι ℝ) := ∑ k, Q k

omit [Nonempty ι] [DecidableEq ι] [DecidableEq E] in
theorem price_identity (P : E → Matrix ι ι ℝ) (γ : ℝ) (Q : Option E → Matrix ι ι ℝ)
    (L : Matrix ι ι ℝ) (p : E → ℝ) :
    (∑ k, (Q k * block P γ L p k).trace) =
      (totalTest Q * L).trace - (∑ e, price P γ Q e) + ∑ e, p e * price P γ Q e := by
  unfold totalTest
  rw [Fintype.sum_option, Fintype.sum_option, Matrix.add_mul, Matrix.trace_add,
    Finset.sum_mul, Matrix.trace_sum]
  simp only [block, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  rw [add_sub_assoc, add_assoc, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by unfold price; ring

/-- Guarantees made separately by each response. -/
structure Valid (P : E → Matrix ι ι ℝ) (γ B R : ℝ) (groups : F → Finset E)
    (vec : S → ι → ℝ) (A : S → ℝ) (L : Matrix ι ι ℝ) (p : E → ℝ) : Prop where
  grid : OnGrid (denominator (Fintype.card E)) L
  integral (e : E) : Clears 1 (p e)
  symmetric : L.IsHermitian
  nonneg (e : E) : 0 ≤ p e
  budget (f : F) : ∑ e ∈ groups f, p e ≤ B
  cut (s : S) : vec s ⬝ᵥ L *ᵥ vec s ≤ 22 * A s
  norm_bound : (1 - (R⁻¹ • response P γ L p)^2).PosSemidef

/-- The real-valued response oracle. It receives the PSD blocks, never the
history. This is a local condition on the geometry and the cut tests. -/
def Responds (P : E → Matrix ι ι ℝ) (γ B μ R : ℝ) (groups : F → Finset E)
    (vec : S → ι → ℝ) (A : S → ℝ) : Prop :=
  ∀ Q : Option E → Matrix ι ι ℝ, Test Q →
    ∃ L p, Valid P γ B R groups vec A L p ∧
      μ ≤ (totalTest Q * L).trace - (∑ e, price P γ Q e) + ∑ e, p e * price P γ Q e


variable {P : E → Matrix ι ι ℝ} {γ B μ R : ℝ} {groups : F → Finset E}
  {vec : S → ι → ℝ} {A : S → ℝ}

/-- A failed test has a witness at an actual Taylor query after a valid prefix.
The same horizon and shift are used throughout the attempt. -/
def Interrupted (P : E → Matrix ι ι ℝ) (γ B μ R : ℝ) (groups : F → Finset E)
    (vec : S → ι → ℝ) (A : S → ℝ) (abort : (Option E → Matrix ι ι ℝ) → Prop)
    (T a : ℕ) : Prop :=
  ∃ j < T, ∃ (L : ℕ → Matrix ι ι ℝ) (p : ℕ → E → ℝ),
    (∀ k < j, Valid P γ B R groups vec A (L k) (p k) ∧
      15*(μ/R)/16 ≤ payoff
        (state (fun i => response P γ (L i) (p i)) (μ/R/4) R k)
        (R⁻¹ • response P γ (L k) (p k))) ∧
    let H := state (fun i => response P γ (L i) (p i)) (μ/R/4) R j
    let Q := normalized (Taylor.partialExp H (μ/R/4*T) a)
    Test Q ∧ abort Q

def Trial (P : E → Matrix ι ι ℝ) (γ B μ R : ℝ) (groups : F → Finset E)
    (vec : S → ι → ℝ) (A : S → ℝ) (abort : (Option E → Matrix ι ι ℝ) → Prop) : Prop :=
  ∀ Q, Test Q → abort Q ∨
    ∃ L p, Valid P γ B R groups vec A L p ∧
      μ ≤ (totalTest Q * L).trace - (∑ e, price P γ Q e) + ∑ e, p e * price P γ Q e

variable {abort : (Option E → Matrix ι ι ℝ) → Prop}

private theorem make_run_until (hP : ∀ e, (P e).PosSemidef) (hμ : 0 < μ) (hR : 0 < R)
    (h : Trial P γ B μ R groups vec A abort) (T a : ℕ)
    (ha : Taylor.Sufficient (μ/R/4*T) (μ/R) a) (N : ℕ) (hN : N ≤ T) :
    Interrupted P γ B μ R groups vec A abort T a ∨
    ∃ (L : ℕ → Matrix ι ι ℝ) (p : ℕ → E → ℝ), ∀ j < N,
      Valid P γ B R groups vec A (L j) (p j) ∧
      15*(μ/R)/16 ≤ payoff
        (state (fun k => response P γ (L k) (p k)) (μ/R/4) R j)
        (R⁻¹ • response P γ (L j) (p j)) := by
  induction N with
  | zero => exact Or.inr ⟨0,0,by simp⟩
  | succ n ih =>
    rcases ih (by omega) with hstop|⟨L,p,hrun⟩
    · exact Or.inl hstop
    let H := state (fun k => response P γ (L k) (p k)) (μ/R/4) R
    have hh : (H n).IsHermitian := by
      unfold H state
      apply Matrix.IsHermitian.smul _ (star_trivial _)
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun k hk =>
        (response_hermitian hP (hrun k (Finset.mem_range.mp hk)).1.symmetric _ _).eq
    have hr : Taylor.InRange (H n) (μ/R/4*T) := by
      apply Taylor.state_range (by positivity) (Nat.le_of_succ_le hN)
      · intro k hk
        exact response_hermitian hP (hrun k hk).1.symmetric _ _
      · intro k hk
        exact (hrun k hk).1.norm_bound
    let X := Taylor.partialExp (H n) (μ/R/4*T) a
    have ht : Test (normalized X) :=
      normalized_test (Taylor.partial_psd hh hr ha) (Taylor.partial_trace_pos hh hr ha)
    rcases h _ ht with hstop|⟨l,q,hvalid,hprice⟩
    · exact Or.inl ⟨n,hN,L,p,hrun,ht,hstop⟩
    right
    let L' := Function.update L n l
    let p' := Function.update p n q
    have hprev (j : ℕ) (hj : j ≤ n) :
        state (fun k => response P γ (L' k) (p' k)) (μ/R/4) R j = H j := by
      unfold H state
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      have hkn : k ≠ n := ((Finset.mem_range.mp hk).trans_le hj).ne
      dsimp only
      rw [show L' k = L k from Function.update_of_ne hkn _ _,
        show p' k = p k from Function.update_of_ne hkn _ _]
    refine ⟨L',p',fun j hj => ?_⟩
    rw [hprev j (Nat.le_of_lt_succ hj)]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hj'
    · simp only [L',p',Function.update_self]
      refine ⟨hvalid, ?_⟩
      have hg := (response_hermitian hP hvalid.symmetric γ q).smul
        (show IsSelfAdjoint R⁻¹ from star_trivial _)
      have he := (abs_le.mp (Taylor.payoff_error hh hr ha hg hvalid.norm_bound)).2
      have hp : μ/R ≤ (X * (R⁻¹ • response P γ l q)).trace / X.trace := by
        rw [response, normalized_payoff, price_identity, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left hprice (inv_nonneg.mpr hR.le)
      unfold X at hp
      linarith only [hp,he]
    · rw [show L' j = L j from Function.update_of_ne hj'.ne _ _,
        show p' j = p j from Function.update_of_ne hj'.ne _ _]
      exact hrun j hj'

def Average (P : E → Matrix ι ι ℝ) (γ B : ℝ) (groups : F → Finset E)
    (vec : S → ι → ℝ) (A : S → ℝ) : Prop :=
    ∃ L' : Matrix ι ι ℝ, ∃ kept : Finset E,
      IsRationalMatrix L' ∧ L'.PosSemidef ∧ (∀ s, vec s ⬝ᵥ L' *ᵥ vec s ≤ 22*A s) ∧
      (∀ e ∈ kept, (L' - (γ / 2) • P e).PosSemidef) ∧
      ∀ f, (((groups f) \ kept).card : ℝ) ≤ 2*B

/-- The winning attempt retains its actual history. The matrix and the
retained set are both determined by this history. -/
def Completed (P : E → Matrix ι ι ℝ) (γ B μ R : ℝ) (groups : F → Finset E)
    (vec : S → ι → ℝ) (A : S → ℝ) (T : ℕ) : Prop :=
  ∃ a, Taylor.Sufficient (μ/R/4*T) (μ/R) a ∧
    (∀ k, Taylor.Sufficient (μ/R/4*T) (μ/R) k → a ≤ k) ∧
    0 < T ∧ ∃ (L : ℕ → Matrix ι ι ℝ) (p : ℕ → E → ℝ),
    (∀ j < T, Valid P γ B R groups vec A (L j) (p j) ∧
      15*(μ/R)/16 ≤ payoff
        (state (fun i => response P γ (L i) (p i)) (μ/R/4) R j)
        (R⁻¹ • response P γ (L j) (p j))) ∧
    ∃ L' : Matrix ι ι ℝ, ∃ kept : Finset E,
      L' = mean T L ∧ kept = Finset.univ.filter (fun e => deficit T p e ≤ 1/2) ∧
      IsRationalMatrix L' ∧ L'.PosSemidef ∧ (∀ s, vec s ⬝ᵥ L' *ᵥ vec s ≤ 22*A s) ∧
      (∀ e ∈ kept, (L' - (γ / 2) • P e).PosSemidef) ∧
      ∀ f, (((groups f) \ kept).card : ℝ) ≤ 2*B

omit [Nonempty ι] in
theorem Completed.average {T : ℕ} (h : Completed P γ B μ R groups vec A T) :
    Average P γ B groups vec A := by
  obtain ⟨_,_,_,_,_,_,_,L,keep,_,_,hs⟩ := h
  exact ⟨L,keep,hs⟩

/-- Choose the least sufficient degree once. Stop at the first failed
matrix test or take the exact average of the completed responses. -/
theorem attempt (hP : ∀ e, (P e).PosSemidef) (hγ : 0 ≤ γ) (hμ : 0 < μ)
    (hR : 0 < R) (h : Trial P γ B μ R groups vec A abort) :
    let T := ⌈16 * (Fintype.card (ι × Option E) : ℝ) / (μ/R)^2⌉₊
    Completed P γ B μ R groups vec A T ∨
    ∃ a, Taylor.Sufficient (μ/R/4*T) (μ/R) a ∧
      (∀ k, Taylor.Sufficient (μ/R/4*T) (μ/R) k → a ≤ k) ∧
      Interrupted P γ B μ R groups vec A abort T a := by
  intro T
  have ht : 16 * (Fintype.card (ι × Option E) : ℝ) ≤ T * (μ/R)^2 :=
    (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  obtain ⟨a,ha,hmin⟩ := Taylor.least_terms (μ/R/4*T) (div_pos hμ hR)
  rcases make_run_until hP hμ hR h T a ha T le_rfl with hstop|⟨L,p,hrun⟩
  · exact Or.inr ⟨a,ha,hmin,hstop⟩
  left
  have hT : 0 < T := by
    apply Nat.ceil_pos.mpr
    positivity
  refine ⟨a,ha,hmin,hT,L,p,hrun,?_⟩
  exact auxiliary hP hγ (div_pos hμ hR) hR ht L p groups vec A
    (fun j hj => (hrun j hj).1.grid.rational (denominator_pos _))
    (fun j hj => (hrun j hj).1.symmetric) (fun j hj => (hrun j hj).1.nonneg)
    (fun j hj => (hrun j hj).1.budget) (fun j hj => (hrun j hj).1.cut)
    (fun j hj => (hrun j hj).1.norm_bound) (fun j hj => (hrun j hj).2)

theorem from_responses (hP : ∀ e, (P e).PosSemidef) (hγ : 0 ≤ γ) (hμ : 0 < μ)
    (hR : 0 < R) (h : Responds P γ B μ R groups vec A) :
    Average P γ B groups vec A := by
  have ht : Trial P γ B μ R groups vec A (fun _ => False) :=
    fun Q hQ => Or.inr (h Q hQ)
  rcases attempt hP hγ hμ hR ht with hav|⟨_,_,_,_,_,_,_,_,_,hf⟩
  · exact hav.average
  · exact hf.elim

end ThinTrees.Form
