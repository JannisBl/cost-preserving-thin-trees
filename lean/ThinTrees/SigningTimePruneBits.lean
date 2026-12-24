module

public import ThinTrees.SigningTimePruneCost

@[expose] public section

/-! # Width of the entries accumulated during pruning

Only rows that the loop has actually accepted enter the sums. The
none block bounds every matrix entry; the individual group budgets
bound each integral penalty. This gives a width bound even if a
partial sum is formed before common factors are cancelled.
-/

noncomputable section
namespace ThinTrees.Refined
open Matrix Finset Form ThinTrees.Frame

variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  {P : Pool T}

lemma unit_entry {ι : Type} [Fintype ι] [DecidableEq ι] {X : Matrix ι ι ℝ}
    (hs : X.IsHermitian) (hu : (1-X^2).PosSemidef) (i j : ι) : |X i j| ≤ 1 := by
  have hd := hu.diag_nonneg (i := i)
  rw [Matrix.sub_apply,Matrix.one_apply_eq,sq,Matrix.mul_apply,sub_nonneg] at hd
  have he (k) : X k i = X i k := by simpa using hs.apply i k
  have h : ∑ k, X i k ^ 2 ≤ 1 := by simpa only [he,← sq] using hd
  apply abs_le_of_sq_le_sq _ zero_le_one
  rw [one_pow]
  exact (single_le_sum (f := fun k => X i k ^ 2) (fun k _ => sq_nonneg _) (mem_univ j)).trans h

lemma form_entry_bound {r : Row P} (h : r.ValidAt) (a b : Fin n) :
    |r.real a b| ≤ budget T := by
  have hs := response_hermitian (record_psd P) h.symmetric (gamma t) r.cost
  have hh := unit_entry (hs.smul (show IsSelfAdjoint (budget T)⁻¹ from star_trivial _))
    h.norm_bound (a,none) (b,none)
  have hp := budget_pos T
  simp only [response,Matrix.smul_apply,smul_eq_mul,blockDiagonal_apply,ite_true,block,
    abs_mul,abs_of_pos (inv_pos.mpr hp)] at hh
  exact (inv_mul_le_iff₀ hp).mp hh |>.trans_eq (mul_one _)

lemma penalty_bound {r : Row P} (h : r.ValidAt) (e : P.Edge) :
    |r.cost e| ≤ allowance t := by
  rw [abs_of_nonneg (h.nonneg e)]
  exact (single_le_sum (f := r.cost) (fun i _ => h.nonneg i)
    (show e ∈ P.group e.1 by simp [Pool.group])).trans (h.budget _)

lemma entry_sized {D d B : ℕ} {x : ℚ} (h : Clears D (x:ℝ))
    (hd : 0 < D) (hD : D ≤ 2^d) (hb : |(x:ℝ)| ≤ B) : Sized (d+B) x := by
  obtain ⟨z,hz⟩ := h
  have hs : z.natAbs ≤ D*B := by
    have hx : |(z:ℝ)| ≤ (D:ℝ)*B := by
      rw [← hz,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
    rw [← Nat.cast_le (α := ℤ),Int.natCast_natAbs]
    exact_mod_cast hx
  refine Sized.cast (q := D) (p := z) (by omega) ?_ ?_ ?_
  · rw [pow_add]; exact hs.trans (Nat.mul_le_mul hD Nat.lt_two_pow_self.le)
  · simpa using hD.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right d B))
  rw [Int.cast_natCast,eq_div_iff (by positivity),mul_comm]
  exact hz

def responseBits (n t : ℕ) := (2*(t*n))^2 + (100 * (1+(n+1)+t*n))^12 + t

theorem row_bits {r : Row P} (h : r.ValidAt) :
    (∀ a b, Sized (responseBits n t) (r.form a b)) ∧
    ∀ e, Sized (responseBits n t) (r.penalty e) := by
  have hm : denominator (Fintype.card P.Edge) ≤ 2^((2*(t*n))^2) :=
    (denominator_bound _).trans (by have := P.edge_count; gcongr)
  refine ⟨fun a b => ?_,fun e => ?_⟩
  · have hh := form_entry_bound h a b
    rw [budget,size_trees] at hh
    have h' : |(r.form a b:ℝ)| ≤ ((100 * (1+(n+1)+t*n))^12:ℕ) := by
      push_cast
      exact hh
    exact (entry_sized (h.grid a b) (denominator_pos _) hm h').mono (Nat.le_add_right _ _)
  have ha : allowance t ≤ t := by
    rw [← (power_parameters t).2.1]
    exact (power_limit (a := 1) (u := 4) (by decide) (by decide) t).1
  have hh : |(r.penalty e:ℝ)| ≤ (t:ℝ) := (penalty_bound h e).trans (Nat.cast_le.mpr ha)
  exact (entry_sized (h.integral e) Nat.one_pos (by decide : 1 ≤ 2^0) hh).mono
    (by unfold responseBits; omega)

def accumulationBits (n t : ℕ) := roundLimit n t * (responseBits n t+1) + roundLimit n t

theorem accumulation_poly : Time.Poly (fun z => accumulationBits z z) := by
  simp only [accumulationBits,responseBits]
  repeat' first | exact round_poly | exact Time.Poly.id | exact Time.Poly.const _ |
    apply Time.Poly.add | apply Time.Poly.mul

theorem partial_sums (H : History P) (h : ValidHistory H (rounds P))
    (S : Finset ℕ) (hs : S ⊆ range (rounds P)) :
    (∀ a b, Sized (accumulationBits n t) (∑ j ∈ S, (H j).form a b)) ∧
    ∀ e, Sized (accumulationBits n t) (∑ j ∈ S, (H j).penalty e) := by
  have hc := (card_le_card hs).trans ((card_range _).le.trans (rounds_le P))
  have bound (f : ℕ → ℚ) (hf : ∀ j ∈ S, Sized (responseBits n t) (f j)) :
      Sized (accumulationBits n t) (∑ j ∈ S, f j) := by
    have h' := Sized.sum S.attach (f := fun j => f j.val) (fun j => hf _ j.property)
    rw [card_attach,sum_attach] at h'
    exact h'.mono ((Nat.mul_le_mul_right _ hc).trans (Nat.le_add_right _ _))
  have hr (j) (hj : j ∈ S) := row_bits (h j (mem_range.mp (hs hj))).1
  exact ⟨fun a b => bound _ (fun j hj => (hr j hj).1 a b),
    fun e => bound _ (fun j hj => (hr j hj).2 e)⟩

end ThinTrees.Refined
