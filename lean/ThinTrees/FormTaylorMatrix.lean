module

public import ThinTrees.FormTaylorScalar
public import ThinTrees.Form

@[expose] public section

/-! # Spectrum of the shifted state and its Taylor polynomial -/

noncomputable section
namespace ThinTrees.Form.Taylor

open Matrix NormedSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H G : Matrix ι ι ℝ}

/-- Semidefinite bounds corresponding to the interval [-t,t]. -/
def InRange (H : Matrix ι ι ℝ) (t : ℝ) : Prop :=
  (t • (1 : Matrix ι ι ℝ) + H).PosSemidef ∧
  (t • (1 : Matrix ι ι ℝ) - H).PosSemidef

theorem unit_range (hg : G.IsHermitian) (hg2 : (1-G^2).PosSemidef) : InRange G 1 := by
  unfold InRange
  rw [one_smul]
  constructor
  · have he := posSemidef_self_mul_conjTranspose (1 + G)
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, hg.eq] at he
    have h := (he.add hg2).smul (by norm_num : (0:ℝ) ≤ 1/2)
    rw [show (1+G)*(1+G)+(1-G^2) = (1+G)+(1+G) by noncomm_ring,
      show (1/2:ℝ) • ((1+G)+(1+G)) = 1+G by module] at h
    exact h
  · have he := posSemidef_self_mul_conjTranspose (1 - G)
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hg.eq] at he
    have h := (he.add hg2).smul (by norm_num : (0:ℝ) ≤ 1/2)
    rw [show (1-G)*(1-G)+(1-G^2) = (1-G)+(1-G) by noncomm_ring,
      show (1/2:ℝ) • ((1-G)+(1-G)) = 1-G by module] at h
    exact h

theorem state_range {M : ℕ → Matrix ι ι ℝ} {η R : ℝ} {j T : ℕ}
    (he : 0 ≤ η) (hj : j ≤ T) (hh : ∀ k < j, (M k).IsHermitian)
    (hn : ∀ k < j, (1 - (R⁻¹ • M k)^2).PosSemidef) :
    InRange (state M η R j) (η*T) := by
  have hr (i : ℕ) (hi : i ≤ j) : InRange (state M η R i) (η*i) := by
    induction i with
    | zero => simp [InRange, state, Matrix.PosSemidef.zero]
    | succ i ih =>
      obtain ⟨hp,hm⟩ := ih (by omega)
      obtain ⟨hp',hm'⟩ := unit_range ((hh i hi).smul (star_trivial _)) (hn i hi)
      unfold InRange
      rw [state_next]
      push_cast
      constructor
      · convert hp.add (hm'.smul he) using 1
        module
      · convert hm.add (hp'.smul he) using 1
        module
  have hs : ((η*((T:ℝ)-j)) • (1 : Matrix ι ι ℝ)).PosSemidef :=
    PosSemidef.one.smul (mul_nonneg he (sub_nonneg.mpr (Nat.cast_le.mpr hj)))
  obtain ⟨hl,hu⟩ := hr j le_rfl
  constructor
  · convert hs.add hl using 1
    module
  · convert hs.add hu using 1
    module

private theorem pull_psd (U : unitary (Matrix ι ι ℝ)) {X : Matrix ι ι ℝ}
    (h : (Unitary.conjStarAlgAut ℝ _ U X).PosSemidef) : X.PosSemidef := by
  rwa [Unitary.conjStarAlgAut_apply,
    Unitary.isUnit_coe.posSemidef_star_right_conjugate_iff] at h

theorem spectrum {t : ℝ} (hh : H.IsHermitian) (hr : InRange H t) (i : ι) :
    0 ≤ hh.eigenvalues i + t ∧ hh.eigenvalues i + t ≤ 2*t := by
  let U := Unitary.conjStarAlgAut ℝ _ hh.eigenvectorUnitary
  have hu : H = U (diagonal hh.eigenvalues) := by simpa [U] using hh.spectral_theorem
  obtain ⟨hl,hg⟩ := hr
  rw [hu, ← map_one U, ← map_smul, ← map_add] at hl
  rw [hu, ← map_one U, ← map_smul, ← map_sub] at hg
  have h1 := (pull_psd _ hl).diag_nonneg (i := i)
  have h2 := (pull_psd _ hg).diag_nonneg (i := i)
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one, Matrix.diagonal_apply_eq] at h1 h2
  constructor <;> linarith

/-- This is a finite sum of powers with rational scalar coefficients. -/
def partialExp (H : Matrix ι ι ℝ) (t : ℝ) (n : ℕ) :=
  ∑ k ∈ Finset.range n, (k.factorial:ℝ)⁻¹ • (H + t • (1 : Matrix ι ι ℝ))^k

theorem partial_diagonal (d : ι → ℝ) (t : ℝ) (n : ℕ) :
    partialExp (diagonal d) t n = diagonal (fun i => polynomial n (d i+t)) := by
  have he : diagonal d + t • (1 : Matrix ι ι ℝ) = diagonal (fun i => d i+t) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  unfold partialExp
  rw [he]
  ext i j
  by_cases hij : i = j
  · simp [hij, Matrix.sum_apply, Matrix.diagonal_pow, polynomial, div_eq_inv_mul]
  · simp [hij, Matrix.sum_apply, Matrix.diagonal_pow]

theorem partial_spectral (hh : H.IsHermitian) (t : ℝ) (n : ℕ) :
    partialExp H t n = Unitary.conjStarAlgAut ℝ _ hh.eigenvectorUnitary
      (diagonal (fun i => polynomial n (hh.eigenvalues i+t))) := by
  rw [← partial_diagonal]
  unfold partialExp
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul, map_pow, map_add, map_smul, map_one]
  have hu := hh.spectral_theorem
  simp only [RCLike.ofReal_real_eq_id, Function.id_comp] at hu
  rw [← hu]

theorem partial_psd {t ρ : ℝ} {n : ℕ} (hh : H.IsHermitian) (hr : InRange H t)
    (hs : Sufficient t ρ n) : (partialExp H t n).PosSemidef := by
  rw [partial_spectral hh, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  rw [Matrix.posSemidef_diagonal_iff]
  exact fun i => (positive hs.1 (spectrum hh hr i).1).le

theorem partial_trace_pos [Nonempty ι] {t ρ : ℝ} {n : ℕ} (hh : H.IsHermitian) (hr : InRange H t)
    (hs : Sufficient t ρ n) : 0 < (partialExp H t n).trace := by
  rw [partial_spectral hh, trace_conjugate, Matrix.trace_diagonal]
  exact Finset.sum_pos (fun i _ => positive hs.1 (spectrum hh hr i).1) Finset.univ_nonempty

end ThinTrees.Form.Taylor
