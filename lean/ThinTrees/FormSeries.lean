module

public import ThinTrees.FormSchedule
public import ThinTrees.OptTimeArithmetic

@[expose] public section

/-! # A rational recurrence for all terms of the shifted matrix exponential

A bound on the final rational sum alone would allow cancellations hiding
large intermediate numerators. Here each individual term is PSD and its
trace is bounded by the trace of the whole polynomial. We apply this to
each stored term, then charge an ordinary rational matrix multiplication
and scalar division to compute its successor.
-/

namespace ThinTrees.Form.Taylor
open Matrix Finset Optimization
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def term (W : Matrix ι ι ℚ) : ℕ → Matrix ι ι ℚ
  | 0 => 1
  | k+1 => Matrix.of (fun i j => (term W k * W) i j / (k+1:ℕ))

def series (W : Matrix ι ι ℚ) (a : ℕ) := ∑ k ∈ range a, term W k

def reduced (W : Matrix ι ι ℚ) (a : ℕ) :=
  Matrix.of fun i j => series W a i j / (series W a).trace

noncomputable section

variable {W : Matrix ι ι ℚ} {H : Matrix ι ι ℝ} {s ρ : ℝ} {a b d k : ℕ}

/-- The cast is entrywise to avoid using spectral operations in the code. -/
def Represents (W : Matrix ι ι ℚ) (X : Matrix ι ι ℝ) := ∀ i j, (W i j : ℝ) = X i j

theorem term_spec {X : Matrix ι ι ℝ} (hw : Represents W X) (k : ℕ) :
    Represents (term W k) ((k.factorial:ℝ)⁻¹ • X^k) := by
  induction k with
  | zero => intro i j; simp [term,Matrix.one_apply]; split <;> simp
  | succ k ih =>
    intro i j
    rw [term,of_apply,Rat.cast_div,Matrix.mul_apply,Rat.cast_sum]
    simp only [Rat.cast_mul,ih _ _,hw _ _,Matrix.smul_apply,smul_eq_mul,mul_assoc,← mul_sum,
      mul_inv,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ,Matrix.mul_apply]
    push_cast; ring

theorem series_spec (hw : Represents W (H + s • (1 : Matrix ι ι ℝ))) (a : ℕ) :
    Represents (series W a) (partialExp H s a) := by
  intro i j
  rw [series,partialExp,Matrix.sum_apply,Matrix.sum_apply,Rat.cast_sum]
  exact sum_congr rfl fun k _ => term_spec hw k i j

theorem reduced_spec (hw : Represents W (H + s • (1 : Matrix ι ι ℝ))) (a : ℕ) :
    let Y := partialExp H s a
    Represents (reduced W a) (Y.trace⁻¹ • Y) := by
  intro Y i j
  rw [reduced,of_apply,Rat.cast_div]
  simp only [Matrix.trace,diag_apply,Rat.cast_sum,
    series_spec hw a _ _,Y,Matrix.smul_apply,smul_eq_mul,div_eq_inv_mul]

omit [Fintype ι] [DecidableEq ι] in
theorem bits_entry {X : Matrix ι ι ℝ} (hw : Represents W X) (h : Height b X)
    (i j : ι) : Bits b (W i j) := by
  obtain ⟨D,hD,hd,hg,hu⟩ := h
  obtain ⟨p,hp⟩ := hg i j
  have he := hu i j
  rw [hp,← Int.cast_abs,← Int.natCast_natAbs] at he
  apply Bits.of_fraction (p := p) (q := D)
  · exact_mod_cast hD.ne'
  · exact_mod_cast he
  · simpa using hd
  apply Rat.cast_injective (α := ℝ)
  push_cast
  rw [hw,eq_div_iff (by positivity),mul_comm,hp]

theorem term_height (hh : H.IsHermitian) (hr : InRange H s) (hs : Sufficient s ρ a)
    (hg : OnGrid d (H + s • (1 : Matrix ι ι ℝ))) (hd : 0 < d) (hdb : d ≤ 2^b)
    (hk : k < a) :
    Height (bits b (Fintype.card ι) a) ((k.factorial:ℝ)⁻¹ • (H + s • (1 : Matrix ι ι ℝ))^k) := by
  let X := H + s • (1 : Matrix ι ι ℝ)
  let D := a.factorial * d^a
  let Y (j : ℕ) := (j.factorial:ℝ)⁻¹ • X^j
  have hp : X.PosSemidef := by unfold X; rw [add_comm]; exact hr.1
  have hy (j : ℕ) : (Y j).PosSemidef := (hp.pow j).smul (by positivity)
  have htr : (Y k).trace ≤ (partialExp H s a).trace := by
    rw [partialExp,Matrix.trace_sum]
    exact single_le_sum (f := fun i => (Y i).trace)
      (fun i _ => (hy i).trace_nonneg) (mem_range.mpr hk)
  have hu := polynomial_denominator hdb a
  refine ⟨D,by unfold D; positivity,hu.trans (Nat.pow_le_pow_right (by decide)
    (Nat.le_add_right _ _)),fun i j => ?_,fun i j => ?_⟩
  · exact ((Clears.inv_factorial k).mul (hg.pow k i j)).enlarge
      (Nat.mul_dvd_mul (Nat.factorial_dvd_factorial hk.le) (pow_dvd_pow d hk.le))
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg D),bits,pow_add]
  exact mul_le_mul (by exact_mod_cast hu)
    ((entry_bound (hy k) i j).trans (htr.trans (polynomial_trace hh hr hs)))
    (abs_nonneg _) (by positivity)

def inStep (W : Matrix ι ι ℚ) (k : ℕ) (r : ℚ) :=
  ∃ i j, r = W i j ∨ r = term W k i j

def inTable (W : Matrix ι ι ℚ) (a : ℕ) (r : ℚ) :=
  ∃ k < a, ∃ i j, r = term W k i j

def multiplyCost (m b a : ℕ) := 1 + m * ((b+1+(b+1)+1)+1) + (a+1) + 1
def sumCost (a b : ℕ) := 1 + a * ((b+1)+1)
def divideCost (m a b : ℕ) := sumCost a b + (1 + m*(sumCost a b+1)) + 1

theorem term_work (hw : Represents W (H + s • (1 : Matrix ι ι ℝ)))
    (hh : H.IsHermitian) (hr : InRange H s) (hs : Sufficient s ρ a)
    (hg : OnGrid d (H + s • (1 : Matrix ι ι ℝ))) (hd : 0 < d) (hdb : d ≤ 2^b)
    (hk : k+1 < a) (i j : ι) :
    let c := bits b (Fintype.card ι) a
    Work (inStep W k) (multiplyCost (Fintype.card ι) c a) (term W (k+1) i j) := by
  intro c
  have hW : Height c (H + s • (1 : Matrix ι ι ℝ)) := by
    simpa [c] using term_height hh hr hs hg hd hdb (show 1 < a by omega)
  have hprev := bits_entry (term_spec hw k) (term_height hh hr hs hg hd hdb (by omega : k < a))
  rw [term,Matrix.of_apply,Matrix.mul_apply]
  have cell (l : ι) : Work (inStep W k) (c+1+(c+1)+1) (term W k i l * W l j) :=
    .mul (.read ⟨i,l,.inr rfl⟩ (hprev _ _)) (.read ⟨l,j,.inl rfl⟩ (bits_entry hw hW _ _))
  have h := (Work.sum univ _ (fun l _ => cell l)).div
    ((Work.nat (I := inStep W k) (k+1)).mono (by omega : k+1+1 ≤ a+1))
  simpa [multiplyCost] using h

theorem reduced_work (hw : Represents W (H + s • (1 : Matrix ι ι ℝ)))
    (hh : H.IsHermitian) (hr : InRange H s) (hs : Sufficient s ρ a)
    (hg : OnGrid d (H + s • (1 : Matrix ι ι ℝ))) (hd : 0 < d) (hdb : d ≤ 2^b)
    (i j : ι) :
    let c := bits b (Fintype.card ι) a
    Work (inTable W a) (divideCost (Fintype.card ι) a c) (reduced W a i j) := by
  intro c
  have h (u v : ι) : Work (inTable W a) (sumCost a c) (series W a u v) := by
    rw [series,Matrix.sum_apply]
    unfold sumCost
    have ht (k : ℕ) (hk : k ∈ range a) :
        Work (inTable W a) (c+1) (term W k u v) :=
      .read ⟨k,mem_range.mp hk,u,v,rfl⟩ (bits_entry (term_spec hw k)
        (term_height hh hr hs hg hd hdb (mem_range.mp hk)) u v)
    simpa using Work.sum (range a) _ ht
  have hp := (h i j).div (Work.sum univ _ (fun u _ => h u u))
  simpa only [reduced,of_apply,Matrix.trace,diag_apply,card_univ,divideCost] using hp

/-- Store all earlier terms, so the cost of reading a term is its width
and each of its entries is computed only once. The trace may be recomputed
separately for every output entry. -/
def seriesCost (m a b : ℕ) :=
  a * (m*m) * (2+multiplyCost m b a) + m*m*divideCost m a b

end
end ThinTrees.Form.Taylor
