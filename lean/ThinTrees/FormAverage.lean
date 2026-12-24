module

public import ThinTrees.RationalForm

@[expose] public section

/-! # Averaging block responses and removing exceptions (Lemma 2.1) -/

noncomputable section
namespace ThinTrees.Form

open Matrix
variable {ι E F S : Type*} [DecidableEq E] [Fintype E] [Fintype ι]

/-- The extra block indexed by none checks positivity of the form itself. -/
def block (P : E → Matrix ι ι ℝ) (γ : ℝ) (L : Matrix ι ι ℝ) (p : E → ℝ) :
    Option E → Matrix ι ι ℝ
  | none => L
  | some e => L - (γ * (1 - p e)) • P e

def response (P : E → Matrix ι ι ℝ) (γ : ℝ) (L : Matrix ι ι ℝ) (p : E → ℝ) :=
  Matrix.blockDiagonal (block P γ L p)

omit [Fintype E] [Fintype ι] in
theorem response_hermitian {P : E → Matrix ι ι ℝ} (hp : ∀ e, (P e).PosSemidef)
    {L : Matrix ι ι ℝ} (hl : L.IsHermitian) (γ : ℝ) (p : E → ℝ) :
    (response P γ L p).IsHermitian := by
  rw [Matrix.IsHermitian, response, Matrix.blockDiagonal_conjTranspose]
  congr 1
  funext e
  cases e with
  | none => exact hl.eq
  | some e => exact (hl.sub ((hp e).isHermitian.smul (star_trivial _))).eq

variable (T : ℕ)

/-- Arithmetic means of the response forms and deficits. -/
def mean (L : ℕ → Matrix ι ι ℝ) : Matrix ι ι ℝ := (T : ℝ)⁻¹ • ∑ j ∈ Finset.range T, L j
def deficit (p : ℕ → E → ℝ) (e : E) := (T : ℝ)⁻¹ * ∑ j ∈ Finset.range T, p j e

omit [DecidableEq E] [Fintype E] in
theorem mean_cuts (ht : 0 < T) (L : ℕ → Matrix ι ι ℝ) (v : ι → ℝ) (A : ℝ)
    (hcut : ∀ j < T, v ⬝ᵥ (L j) *ᵥ v ≤ 22 * A) :
    v ⬝ᵥ (mean T L) *ᵥ v ≤ 22 * A := by
  have hT : (0 : ℝ) < T := by exact_mod_cast ht
  rw [mean, smul_mulVec, dotProduct_smul, smul_eq_mul, sum_mulVec, dotProduct_sum]
  apply (inv_mul_le_iff₀ hT).mpr
  simpa using Finset.sum_le_sum (s := Finset.range T)
    (fun j hj => hcut j (Finset.mem_range.mp hj))

omit [Fintype E] [DecidableEq E] in
theorem exceptions (ht : 0 < T) (H : Finset E) (p : ℕ → E → ℝ) (B : ℝ)
    (hn : ∀ j < T, ∀ e, 0 ≤ p j e)
    (hB : ∀ j < T, (∑ e ∈ H, p j e) ≤ B) :
    ((H.filter (fun e => 1/2 < deficit T p e)).card : ℝ) ≤ 2 * B := by
  have hT : (0 : ℝ) < T := by exact_mod_cast ht
  have hp (e : E) : 0 ≤ deficit T p e := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun j hj => hn _ (Finset.mem_range.mp hj) e)
  have hs : ∑ e ∈ H, deficit T p e ≤ B := by
    unfold deficit
    rw [← Finset.mul_sum, Finset.sum_comm]
    apply (inv_mul_le_iff₀ hT).mpr
    simpa using Finset.sum_le_sum (s := Finset.range T)
      (fun j hj => hB j (Finset.mem_range.mp hj))
  let X := H.filter (fun e => 1/2 < deficit T p e)
  have hsub : X ⊆ H := Finset.filter_subset _ _
  calc
    _ = ∑ _e ∈ X, (1 : ℝ) := by simp [X]
    _ ≤ ∑ e ∈ X, 2 * deficit T p e := Finset.sum_le_sum fun e he =>
      by linarith only [(Finset.mem_filter.mp he).2]
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun e _ _ => hp e)).trans hs) (by norm_num)

omit [Fintype E] [Fintype ι] in
theorem sum_block (P : E → Matrix ι ι ℝ) (γ : ℝ) (L : ℕ → Matrix ι ι ℝ)
    (p : ℕ → E → ℝ) (idx : Option E) :
    (∑ j ∈ Finset.range T, response P γ (L j) (p j)).submatrix
      (fun i => (i,idx)) (fun i => (i,idx)) =
      ∑ j ∈ Finset.range T, block P γ (L j) (p j) idx := by
  ext i k
  simp [Matrix.sum_apply, response, Matrix.blockDiagonal_apply_eq]

omit [Fintype E] [Fintype ι] in
theorem mean_psd (P : E → Matrix ι ι ℝ) (γ : ℝ) (L : ℕ → Matrix ι ι ℝ)
    (p : ℕ → E → ℝ)
    (h : (∑ j ∈ Finset.range T, response P γ (L j) (p j)).PosSemidef) :
    (mean T L).PosSemidef := by
  have hb := h.submatrix (fun i => (i,none))
  rw [sum_block] at hb
  exact hb.smul (by positivity)

omit [Fintype E] [Fintype ι] in
theorem mean_dominates (ht : 0 < T) {P : E → Matrix ι ι ℝ} {γ : ℝ}
    (hγ : 0 ≤ γ) (L : ℕ → Matrix ι ι ℝ) (p : ℕ → E → ℝ)
    (h : (∑ j ∈ Finset.range T, response P γ (L j) (p j)).PosSemidef)
    (e : E) (hp : (P e).PosSemidef) (he : deficit T p e ≤ 1/2) :
    (mean T L - (γ/2) • P e).PosSemidef := by
  have hT : (0 : ℝ) < T := by exact_mod_cast ht
  have hb := h.submatrix (fun i => (i,some e))
  rw [sum_block] at hb
  simp only [block, Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hb
  have hshift : 0 ≤ γ * (1 - deficit T p e) - γ/2 := by
    nlinarith only [mul_le_mul_of_nonneg_left he hγ]
  have hh := (hb.smul (inv_nonneg.mpr hT.le)).add (hp.smul hshift)
  rw [smul_sub, smul_smul] at hh
  have heq : (T:ℝ)⁻¹ * (γ * ((T:ℝ) - ∑ j ∈ Finset.range T, p j e)) =
      γ * (1 - deficit T p e) := by unfold deficit; field_simp
  rw [heq, sub_smul, sub_add_sub_cancel] at hh
  exact hh

/-- The global response bound yields all original cut inequalities and a
separate budget of failed records in each quotient. -/
theorem extract (ht : 0 < T) {P : E → Matrix ι ι ℝ} (hP : ∀ e, (P e).PosSemidef)
    {γ B : ℝ} (hγ : 0 ≤ γ) (L : ℕ → Matrix ι ι ℝ) (p : ℕ → E → ℝ)
    (groups : F → Finset E) (vec : S → ι → ℝ) (A : S → ℝ)
    (hrat : ∀ j < T, IsRationalMatrix (L j))
    (hn : ∀ j < T, ∀ e, 0 ≤ p j e)
    (hB : ∀ j < T, ∀ f, (∑ e ∈ groups f, p j e) ≤ B)
    (hcut : ∀ j < T, ∀ s, vec s ⬝ᵥ (L j) *ᵥ vec s ≤ 22 * A s)
    (h : (∑ j ∈ Finset.range T, response P γ (L j) (p j)).PosSemidef) :
    ∃ L' : Matrix ι ι ℝ, ∃ kept : Finset E,
      L' = mean T L ∧ kept = Finset.univ.filter (fun e => deficit T p e ≤ 1/2) ∧
      IsRationalMatrix L' ∧ L'.PosSemidef ∧ (∀ s, vec s ⬝ᵥ L' *ᵥ vec s ≤ 22*A s) ∧
      (∀ e ∈ kept, (L' - (γ / 2) • P e).PosSemidef) ∧
      ∀ f, (((groups f) \ kept).card : ℝ) ≤ 2*B := by
  let kept := Finset.univ.filter fun e => deficit T p e ≤ 1/2
  have hm : IsRationalMatrix (mean T L) :=
    (IsRationalMatrix.sum (s := Finset.range T) (f := L)
      (fun j hj => hrat j (Finset.mem_range.mp hj))).smul (RationalValue.nat T).inv
  refine ⟨mean T L, kept, rfl, rfl, hm, mean_psd T P γ L p h, fun s => mean_cuts T ht L (vec s)
    (A s) (fun j hj => hcut j hj s), fun e he =>
      mean_dominates T ht hγ L p h e (hP e) (Finset.mem_filter.mp he).2, ?_⟩
  intro f
  rw [show groups f \ kept = (groups f).filter (fun e => 1/2 < deficit T p e) by
    ext; simp [kept]]
  exact exceptions T ht _ _ _ hn (fun j hj => hB j hj f)

end ThinTrees.Form
