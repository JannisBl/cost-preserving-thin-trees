module

public import ThinTrees.FormTaylorBits

@[expose] public section
/-! # Size of minors and of the principal linear systems

For an input with common denominator D, every k by k minor has denominator
D^k and numerator at most k! times the kth power of the entry bound.
Cramer's rule cancels the common denominator in each principal system.
-/

noncomputable section
namespace ThinTrees.Form
open Matrix Finset

variable {ι α : Type*} {b d : ℕ} {X : Matrix ι ι ℝ}

def minorBits (k b : ℕ) := k^2 + b*k

theorem Height.submatrix (h : Height b X) (r c : α → ι) :
    Height b (X.submatrix r c) := by
  obtain ⟨d,hd,hb,hg,hv⟩ := h
  exact ⟨d,hd,hb,fun i j => hg _ _,fun i j => hv _ _⟩

variable [Fintype ι] [DecidableEq ι]

theorem OnGrid.det_bound (hg : OnGrid d X) (hv : ∀ i j, |(d:ℝ)*X i j| ≤ (2:ℝ)^b) :
    ∃ z : ℤ, ((d:ℝ)^Fintype.card ι) * X.det = z ∧
      z.natAbs ≤ 2^minorBits (Fintype.card ι) b := by
  unfold OnGrid Clears at hg
  choose f hf using hg
  let M := Matrix.of f
  have he : (d:ℝ) • X = M.map (fun z => (z:ℝ)) := by
    ext i j
    exact hf i j
  refine ⟨M.det,by rw [← det_smul,he,Int.cast_det],?_⟩
  let k := Fintype.card ι
  have he' (i j) : AbsoluteValue.abs (M i j) ≤ (2:ℤ)^b := by
    have hi := hv i j
    rw [hf] at hi
    change |f i j| ≤ (2:ℤ)^b
    exact_mod_cast hi
  have hb := Matrix.det_le (A := M) (abv := AbsoluteValue.abs) he'
  rw [nsmul_eq_mul] at hb
  have h₁ : M.det.natAbs ≤ k.factorial * (2^b)^k := by
    rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs]
    exact_mod_cast hb
  have h₂ : k.factorial ≤ 2^(k^2) := by
    rw [sq,pow_mul]
    exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
  refine h₁.trans ?_
  unfold minorBits
  rw [pow_add,pow_mul 2 b]
  exact Nat.mul_le_mul_right _ h₂

omit [Fintype ι] [DecidableEq ι] in
/-- The two integer bounds use the same exponent for every entry of the
solution. This applies to a principal matrix with a column from the input. -/
theorem Height.principal_solution (h : Height b X) [Fintype α] [DecidableEq α]
    (r : α → ι) (c : ι) (hn : IsUnit (X.submatrix r r).det) (i : α) :
    ∃ p q : ℤ, q ≠ 0 ∧ p.natAbs ≤ 2^minorBits (Fintype.card α) b ∧
      q.natAbs ≤ 2^minorBits (Fintype.card α) b ∧
      ((X.submatrix r r)⁻¹ *ᵥ (fun j => X (r j) c)) i = (p:ℝ) / q := by
  obtain ⟨D,hD,_,hg,hv⟩ := h
  let A := X.submatrix r r
  let y := fun j => X (r j) c
  let B := A.updateCol i y
  have ga : OnGrid D A := fun j k => hg _ _
  have gb : OnGrid D B := by
    intro j k
    by_cases he : k = i
    · subst k; simpa [B,y] using hg (r j) c
    · simpa [B,A,he] using hg (r j) (r k)
  obtain ⟨q,hq,hq'⟩ := ga.det_bound (b := b) (fun j k => hv _ _)
  obtain ⟨p,hp,hp'⟩ := gb.det_bound (b := b) (by
    intro j k
    by_cases he : k = i
    · subst k; simpa [B,y] using hv (r j) c
    · simpa [B,A,he] using hv (r j) (r k))
  have hq0 : (q:ℝ) ≠ 0 := by
    rw [← hq]
    exact mul_ne_zero (by positivity) hn.ne_zero
  refine ⟨p,q,by exact_mod_cast hq0,hp',hq',?_⟩
  have he := congrFun (Matrix.det_smul_inv_mulVec_eq_cramer A y hn) i
  rw [Pi.smul_apply,smul_eq_mul,cramer_apply] at he
  rw [eq_div_iff hq0,← hp,← hq]
  change (A⁻¹ *ᵥ y) i * (_ * A.det) = _ * B.det
  rw [show B.det = _ from he.symm]
  ring

end ThinTrees.Form
