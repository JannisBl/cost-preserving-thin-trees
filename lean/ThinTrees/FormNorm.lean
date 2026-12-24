module

public import ThinTrees.FormMetric

@[expose] public section

/-! # Turning cut and metric expressions into quadratic forms -/

noncomputable section
namespace ThinTrees.Form

open Matrix Finset
open scoped MatrixOrder
variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}

def tri (a b c d : Vertex n) := pair a b - pair a c - pair b d

theorem tri_symm (a b c d : Vertex n) : (tri a b c d).IsHermitian :=
  ((pair_psd _ _).isHermitian.sub (pair_psd _ _).isHermitian).sub (pair_psd _ _).isHermitian

theorem tri_entry (a b c d : Vertex n) (i j : Fin n) : |tri a b c d i j| ≤ 3 := by
  simp only [tri, Matrix.sub_apply]
  apply (abs_sub _ _).trans
  linarith only [abs_sub (pair a b i j) (pair a c i j), pair_entry a b i j,
    pair_entry a c i j, pair_entry b d i j]

theorem lap_entry (T : Pack G x t) (i j : Fin n) : |T.lap i j| ≤ size T := by
  simp only [Pack.lap,Frame.S,Frame.form,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (pair_entry (G.src e) (G.dst e) _ _)

variable {I F : Type} [Fintype I] (M : Marked.Instance I F (Vertex n))

def Z (z : I → I → ℝ) : Mat n :=
  ∑ i, ∑ j, z i j • tri (M.x i) (M.x j) (M.y i) (M.y j)

theorem Z_symm (z : I → I → ℝ) : (Z M z).IsHermitian := by
  simp only [Z,IsHermitian,conjTranspose_sum,conjTranspose_smul,star_trivial,
    (tri_symm _ _ _ _).eq]

theorem Z_cut (z : I → I → ℝ) (s : Vertex n → Bool) :
    ground s ⬝ᵥ Z M z *ᵥ ground s = M.form z (Marked.cut s) := by
  simp only [Z,tri, sum_mulVec,dotProduct_sum,smul_mulVec,dotProduct_smul,smul_eq_mul,
    sub_mulVec,dotProduct_sub,pair_cut,Marked.Instance.form,Marked.Instance.term]

theorem Z_trace (z : I → I → ℝ) (Y : Mat n) :
    (Y * Z M z).trace = M.form z (dist₀ Y) := by
  simp only [Z,tri,Matrix.mul_sum,Matrix.mul_smul,Matrix.mul_sub,trace_sum,trace_smul,
    smul_eq_mul,trace_sub,Marked.Instance.form,Marked.Instance.term,dist₀]

theorem Z_gain {z : I → I → ℝ} (hz : M.Certificate z) (Y : Mat n)
    {ε : ℝ} (hε : 0 ≤ ε) (hd : M.d = dist Y ε) (hn : ∀ i, M.x i ≠ M.y i) :
    M.form z M.d ≤ (Y * Z M z).trace := by
  rw [Z_trace,hd]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left ?_ (hz.nn i j)
  simp only [Marked.Instance.term,dist,ite_eq_right (hn _)]
  split <;> linarith only [hε]

theorem Z_entry {z : I → I → ℝ} (hz : M.Certificate z) (i j : Fin n) :
    |Z M z i j| ≤ 3 * Fintype.card I * M.κ := by
  simp only [Z,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _a : I, M.κ * 3 := by
      refine sum_le_sum fun a _ => (abs_sum_le_sum_abs _ _).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (hz.row a) (by norm_num : (0:ℝ) ≤ 3))
      rw [Finset.sum_mul]
      refine sum_le_sum fun b _ => ?_
      rw [abs_mul,abs_of_nonneg (hz.nn _ _)]
      exact mul_le_mul_of_nonneg_left (tri_entry _ _ _ _ _ _) (hz.nn _ _)
    _ = _ := by simp; ring

/-- A uniform entry bound multiplied by the dimension dominates the operator norm. -/
theorem normalize {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    {δ R : ℝ} (hR : 0 < R) (hscale : (Fintype.card ι : ℝ) * δ ≤ R)
    (hA : A.IsHermitian) (hδ : 0 ≤ δ) (hb : ∀ i j, |A i j| ≤ δ) :
    (1 - (R⁻¹ • A)^2).PosSemidef := by
  let B := R⁻¹ • A
  have hs : B.IsHermitian := hA.smul (star_trivial _)
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_one.sub (hs.pow _),fun v => ?_⟩
  simp only [star_trivial,sub_mulVec,dotProduct_sub,one_mulVec,sub_nonneg,sq,← mulVec_mulVec]
  change v ⬝ᵥ B *ᵥ B *ᵥ v ≤ _
  rw [dotProduct_mulVec,← mulVec_transpose,hs.isSymm.eq]
  have hrow (i : ι) : (B *ᵥ v) i ^ 2 ≤
      ((Fintype.card ι : ℝ) * (R⁻¹ * δ)^2) * (v ⬝ᵥ v) := by
    refine (sum_mul_sq_le_sq_mul_sq univ (B i) v).trans ?_
    rw [show (∑ j, v j ^ 2) = v ⬝ᵥ v by simp [dotProduct,sq]]
    apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => mul_self_nonneg _)
    have ha (j : ι) : |B i j| ≤ R⁻¹ * δ := by
      rw [show B i j = R⁻¹ * A i j from rfl,abs_mul,abs_of_pos (inv_pos.mpr hR)]
      exact mul_le_mul_of_nonneg_left (hb _ _) (by positivity)
    simpa using sum_le_sum (s := univ) fun j _ => sq_le_sq.mpr
      ((ha j).trans (le_abs_self _))
  have hh := sum_le_sum (s := univ) fun i _ => hrow i
  rw [sum_const,card_univ,nsmul_eq_mul] at hh
  rw [show B *ᵥ v ⬝ᵥ B *ᵥ v = ∑ i, (B *ᵥ v) i ^ 2 by simp [dotProduct,sq]]
  refine hh.trans ?_
  have hl : (Fintype.card ι : ℝ) * (R⁻¹ * δ) ≤ 1 := by
    rw [mul_left_comm,inv_mul_le_iff₀ hR,mul_one]
    exact hscale
  have h2 : ((Fintype.card ι : ℝ) * (R⁻¹ * δ))^2 ≤ 1 := pow_le_one₀ (by positivity) hl
  convert mul_le_of_le_one_left (show 0 ≤ v ⬝ᵥ v from
    sum_nonneg fun _ _ => mul_self_nonneg _) h2 using 1
  ring

variable (P : Pool T)
def record (e : P.Edge) := edgeForm G (P.label e)

theorem record_psd (e : P.Edge) : (record P e).PosSemidef :=
  pair_psd (G.src (P.label e)) (G.dst (P.label e))

theorem response_norm {γ B C R : ℝ} {L : Mat n} {p : P.Edge → ℝ}
    (hγ : 0 ≤ γ) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hl : L.IsHermitian) (hp : ∀ e, 0 ≤ p e) (hb : ∀ e, p e ≤ B)
    (hbound : ∀ i j, |L i j| ≤ C) (hR : 0 < R)
    (hscale : (Fintype.card (Fin n × Option P.Edge) : ℝ) * (C + γ * (1+B)) ≤ R) :
    (1 - (R⁻¹ •
      response (record P) γ L p)^2).PosSemidef := by
  refine normalize hR hscale (response_hermitian (record_psd P) hl _ _) (by positivity) fun i j => ?_
  rw [response,blockDiagonal_apply]
  split
  · cases i.2 with
    | none => exact (hbound _ _).trans (le_add_of_nonneg_right (by positivity))
    | some e =>
      simp only [block,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
      apply (abs_sub _ _).trans
      refine add_le_add (hbound _ _) ?_
      rw [abs_mul,abs_mul,abs_of_nonneg hγ]
      refine (mul_le_of_le_one_right (by positivity)
        (pair_entry (G.src (P.label e)) (G.dst (P.label e)) i.1 j.1)).trans ?_
      apply mul_le_mul_of_nonneg_left _ hγ
      exact (abs_sub _ _).trans (by simpa [abs_of_nonneg (hp _)] using hb e)
  · rw [abs_zero]; positivity

end ThinTrees.Form
