module

public import ThinTrees.FormArithmetic

@[expose] public section

/-! # Bit bounds for shifted Taylor matrices and their trace normalization

Every entry is represented as an integer divided by one common positive
denominator. The height exponent bounds both numerator magnitudes and the
denominator by a power of two. The shared denominator of the responses does
not grow with the length of the history.
-/

noncomputable section
namespace ThinTrees.Form

open Matrix
variable {ι E F S : Type*} {d e : ℕ} {x : ℝ}

theorem Clears.enlarge (h : Clears d x) (he : d ∣ e) : Clears e x := by
  obtain ⟨k,rfl⟩ := he
  obtain ⟨z,hz⟩ := h
  exact ⟨k*z,by rw [Nat.cast_mul,mul_comm (d:ℝ),mul_assoc,hz]; push_cast; rfl⟩

theorem Clears.inv_factorial (k : ℕ) : Clears k.factorial (k.factorial:ℝ)⁻¹ := by
  have hk := Nat.factorial_pos k
  exact ⟨1, by rw [mul_inv_cancel₀ (by positivity),Int.cast_one]⟩

namespace OnGrid

variable [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℝ}

omit [Fintype ι] in
theorem one (d : ℕ) : OnGrid d (1 : Matrix ι ι ℝ) := by
  intro i j
  rw [Matrix.one_apply]
  split
  · exact Clears.one _
  exact Clears.zero _

omit [DecidableEq ι] in
theorem mul (ha : OnGrid d A) (hb : OnGrid e B) : OnGrid (d*e) (A*B) := by
  intro i j
  rw [Matrix.mul_apply]
  exact Clears.sum fun k _ => (ha i k).mul (hb k j)

theorem pow (ha : OnGrid d A) (k : ℕ) : OnGrid (d^k) (A^k) := by
  induction k with
  | zero => rw [pow_zero]; exact one _
  | succ k ih => rw [pow_succ,pow_succ]; exact ih.mul ha

omit [DecidableEq ι] in
theorem trace (ha : OnGrid d A) : Clears d A.trace := Clears.sum fun i _ => ha i i

end OnGrid

/-- A b-bit magnitude bound with a shared denominator. -/
def Height (b : ℕ) (X : Matrix ι ι ℝ) : Prop :=
  ∃ D : ℕ, 0 < D ∧ D ≤ 2^b ∧ OnGrid D X ∧ ∀ i j, |(D:ℝ)*X i j| ≤ (2:ℝ)^b

namespace Taylor

variable [Fintype ι] [DecidableEq ι] {X H : Matrix ι ι ℝ} {t ρ : ℝ} {a b : ℕ}

/-- Each summand is cleared by a! dᵃ. The same denominator therefore works
for every partial sum, including the final sum. -/
theorem polynomial_grid (hg : OnGrid d (H + t • (1 : Matrix ι ι ℝ))) (a : ℕ) :
    OnGrid (a.factorial * d^a) (partialExp H t a) := by
  apply OnGrid.sum
  intro k hk i j
  have hka := (Finset.mem_range.mp hk).le
  apply ((Clears.inv_factorial k).mul (hg.pow k i j)).enlarge
  exact Nat.mul_dvd_mul (Nat.factorial_dvd_factorial hka) (pow_dvd_pow d hka)

theorem polynomial_denominator (hd : d ≤ 2^b) (a : ℕ) :
    a.factorial * d^a ≤ 2^(a^2 + b*a) := by
  have hf : a.factorial ≤ 2^(a^2) := by
    rw [sq,pow_mul]
    exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
  rw [pow_add,pow_mul]
  exact Nat.mul_le_mul hf (Nat.pow_le_pow_left hd _)

theorem polynomial_trace (hh : H.IsHermitian) (hr : InRange H t) (hs : Sufficient t ρ a) :
    (partialExp H t a).trace ≤ (2:ℝ)^(Fintype.card ι + 2*a) := by
  rw [partial_spectral hh, trace_conjugate, Matrix.trace_diagonal,pow_add]
  have hb (i : ι) : polynomial a (hh.eigenvalues i+t) ≤ (2:ℝ)^(2*a) := by
    obtain ⟨hl,hu⟩ := spectrum hh hr i
    have hn : hh.eigenvalues i+t ≤ (a:ℝ)*1 := by linarith [hs.2.1]
    apply (below hl a).trans
    apply (Real.exp_le_exp.mpr hn).trans
    rw [Real.exp_natCast_mul, pow_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_three]) _
  apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)).trans
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_two_pow_self.le) (by positivity)

theorem entry_bound (h : X.PosSemidef) (i j : ι) : |X i j| ≤ X.trace := by
  let v (i : ι) : ι → ℝ := Pi.single i 1
  have ha := h.dotProduct_mulVec_nonneg (v i + v j)
  have hs := h.dotProduct_mulVec_nonneg (v i - v j)
  have he : X j i = X i j := h.1.apply i j
  have ht (k) : X k k ≤ X.trace := Finset.single_le_sum (f := fun u => X u u)
    (fun _ _ => h.diag_nonneg) (Finset.mem_univ k)
  simp only [star_trivial,v,mulVec_add,mulVec_sub,mulVec_single_one,add_dotProduct,
    sub_dotProduct,single_dotProduct,Pi.add_apply,Pi.sub_apply,one_mul,col_apply,he] at ha hs
  exact abs_le.mpr ⟨by linarith [ht i,ht j], by linarith [ht i,ht j]⟩

/-- Trace normalization uses the integer d tr(X) as the new common denominator.
All numerators are unchanged. -/
theorem normalize {c : ℕ} (hg : OnGrid d X) (hd : 0 < d) (hdb : d ≤ 2^b)
    (hp : X.PosSemidef) (ht : 0 < X.trace) (hu : X.trace ≤ (2:ℝ)^c) :
    Height (b+c) X ∧ Height (b+c) (X.trace⁻¹ • X) := by
  have hdc : (d:ℝ) * X.trace ≤ (2:ℝ)^(b+c) := by
    rw [pow_add]
    exact mul_le_mul (by exact_mod_cast hdb) hu ht.le (by positivity)
  have hab (i j) : |(d:ℝ) * X i j| ≤ (2:ℝ)^(b+c) := by
    rw [abs_mul,abs_of_pos (by positivity : (0:ℝ)<d)]
    exact (mul_le_mul_of_nonneg_left (entry_bound hp i j) (Nat.cast_nonneg _)).trans hdc
  refine ⟨⟨d,hd,hdb.trans (Nat.pow_le_pow_right (by decide) (by omega)),hg,hab⟩,?_⟩
  obtain ⟨z,hz⟩ := hg.trace
  have hz₀ : 0 < z := by exact_mod_cast (show (0:ℝ)<z by rw [← hz]; positivity)
  have hz' : (z.toNat:ℝ) = d * X.trace := by
    rw [hz,←Int.cast_natCast,Int.toNat_of_nonneg hz₀.le]
  have he (i j) : (z.toNat:ℝ) * (X.trace⁻¹ • X) i j = d * X i j := by
    rw [hz',Matrix.smul_apply,smul_eq_mul]
    field_simp
  refine ⟨z.toNat, (by omega), ?_, ?_, ?_⟩
  · rw [← hz'] at hdc
    exact_mod_cast hdc
  · intro i j
    obtain ⟨u,hu⟩ := hg i j
    exact ⟨u,(he i j).trans hu⟩
  · intro i j
    rw [he]
    exact hab i j

def bits (dsize n a : ℕ) := (a^2 + dsize*a) + (n + 2*a)

theorem height [Nonempty ι] (hh : H.IsHermitian) (hr : InRange H t)
    (hs : Sufficient t ρ a) (hg : OnGrid d (H + t • (1 : Matrix ι ι ℝ)))
    (hd : 0 < d) (hdb : d ≤ 2^b) :
    let X := partialExp H t a
    Height (bits b (Fintype.card ι) a) X ∧
      Height (bits b (Fintype.card ι) a) (X.trace⁻¹ • X) :=
  normalize (polynomial_grid hg a) (by positivity) (polynomial_denominator hdb _)
    (partial_psd hh hr hs) (partial_trace_pos hh hr hs) (polynomial_trace hh hr hs)

end Taylor

section History

variable [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E]
  {P : E → Matrix ι ι ℝ} {γ B R : ℝ} {groups : F → Finset E}
  {vec : S → ι → ℝ} {A : S → ℝ} {L : ℕ → Matrix ι ι ℝ} {p : ℕ → E → ℝ}

theorem Valid.grid_response {l : Matrix ι ι ℝ} {q : E → ℝ}
    (h : Valid P γ B R groups vec A l q) (hP : ∀ e, OnGrid 1 (P e)) (hγ : Clears 1 γ) :
    OnGrid (denominator (Fintype.card E)) (response P γ l q) := by
  have hg : Clears (denominator (Fintype.card E)) γ := hγ.enlarge (one_dvd _)
  have hb (k : Option E) : OnGrid (denominator (Fintype.card E)) (block P γ l q k) := by
    cases k with
    | none => exact h.grid
    | some e => exact h.grid.sub ((hP e).smul (hg.mul_int ((Clears.one 1).sub (h.integral e))))
  intro i j
  rw [response,blockDiagonal_apply]
  split
  · exact hb _ _ _
  · exact Clears.zero _

omit [DecidableEq ι] [DecidableEq E] in
/-- The bit bound for the entire trace-normalized polynomial holds for
every diagonal block with the same denominator. -/
theorem Height.block {X : Big ι E} {b : ℕ} (h : Height b (X.trace⁻¹ • X)) (k : Option E) :
    Height b (normalized X k) := by
  obtain ⟨D,hD,hb,hg,hu⟩ := h
  exact ⟨D,hD,hb,fun i j => hg (i,k) (j,k),fun i j => hu (i,k) (j,k)⟩

theorem Taylor.history_height [Nonempty ι] {j T a b : ℕ} {μ : ℝ}
    (hP : ∀ e, (P e).PosSemidef) (hpg : ∀ e, OnGrid 1 (P e)) (hγ : Clears 1 γ)
    (hμ : 0 < μ) (hR : 0 < R) (hj : j ≤ T)
    (h : ∀ i < j, Valid P γ B R groups vec A (L i) (p i))
    (hd : 0 < d) (hdb : d ≤ 2^b) (hd₁ : Clears d (-(μ/R/4/R)))
    (hd₂ : Clears d (μ/R/4*T)) (hs : Sufficient (μ/R/4*T) (μ/R) a) :
    let H := state (fun i => response P γ (L i) (p i)) (μ/R/4) R j
    let X := partialExp H (μ/R/4*T) a
    let bits' := bits (b + (2*Fintype.card E)^2) (Fintype.card (ι × Option E)) a
    Height bits' X ∧ ∀ k, Height bits' (normalized X k) := by
  intro H X bits'
  let M := fun i => response P γ (L i) (p i)
  let D := denominator (Fintype.card E)
  have hD := denominator_pos (Fintype.card E)
  have hm (i) (hi : i < j) : (M i).IsHermitian :=
    response_hermitian hP (h i hi).symmetric _ _
  have hh : H.IsHermitian := by
    unfold H state
    apply Matrix.IsHermitian.smul _ (star_trivial _)
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun i hi => (hm i (Finset.mem_range.mp hi)).eq
  have hr : InRange H (μ/R/4*T) :=
    state_range (by positivity) hj hm (fun i hi => (h i hi).norm_bound)
  have hm' : OnGrid D (∑ i ∈ Finset.range j, M i) :=
    OnGrid.sum (fun i hi => (h i (Finset.mem_range.mp hi)).grid_response hpg hγ)
  have hg : OnGrid (d*D) (H + (μ/R/4*T) • (1 : Big ι E)) :=
    OnGrid.add (fun i j => hd₁.mul (hm' i j))
      ((OnGrid.one 1).smul (hd₂.enlarge (dvd_mul_right _ _)))
  have hu : d*D ≤ 2^(b+(2*Fintype.card E)^2) := by
    rw [pow_add]
    exact Nat.mul_le_mul hdb (denominator_bound _)
  obtain ⟨hX,hq⟩ := height hh hr hs hg (Nat.mul_pos hd hD) hu
  exact ⟨hX, hq.block⟩

end History

namespace Taylor

/-- Integer denominator of both the state coefficient and the scalar shift. -/
def scale (n t : ℕ) := 4 * (10 * (n+1)^2) * ((100 * (1 + (n+1) + t*n))^12)^2

variable {n m t : ℕ} {G : Graph (n+1) m} {y : EdgeVec m} {T : Pack G y t}

theorem scale_clears (T : Pack G y t) (N : ℕ) :
    Clears (scale n t) (-(margin n / budget T / 4 / budget T)) ∧
      Clears (scale n t) (margin n / budget T / 4 * N) := by
  rw [margin,budget,size_trees]
  constructor
  · refine ⟨-1,?_⟩
    unfold scale
    push_cast
    field_simp
  · refine ⟨((100 * (1 + ((n:ℤ)+1) + t*n))^12)*N,?_⟩
    unfold scale
    push_cast
    field_simp

/-- Concrete polynomial height at every prefix of a valid run on a record
pool. The expression is polynomial in n, t, the pool size and the number
of terms. `term_bound` bounds the least sufficient number of terms. -/
theorem test_height (P : Pool T) (hn : 0 < n) {j N a : ℕ} (hj : j ≤ N)
    {L : ℕ → Mat n} {p : ℕ → P.Edge → ℝ} {groups : F → Finset P.Edge} {B : ℝ}
    {vec : S → Fin n → ℝ} {A : S → ℝ}
    (h : ∀ i < j, Valid (record P) (gamma t) B (budget T) groups vec A (L i) (p i))
    (hs : Sufficient (margin n / budget T / 4 * N) (margin n / budget T) a) :
    let H := state (fun i => response (record P) (gamma t) (L i) (p i))
      (margin n / budget T / 4) (budget T) j
    let X := partialExp H (margin n / budget T / 4 * N) a
    let b := bits (scale n t + (2*Fintype.card P.Edge)^2)
      (Fintype.card (Fin n × Option P.Edge)) a
    Height b X ∧ ∀ k, Height b (normalized X k) := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨h₁,h₂⟩ := scale_clears T N
  exact history_height (record_psd P)
    (fun e => pair_integral (G.src (P.label e)) (G.dst (P.label e))) (Clears.nat _ _)
    (by unfold margin; positivity) (budget_pos T) hj h
    (by unfold scale; positivity) Nat.lt_two_pow_self.le h₁ h₂ hs

end Taylor
end ThinTrees.Form
