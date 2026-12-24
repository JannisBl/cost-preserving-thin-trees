module

public import ThinTrees.TerminalInner

@[expose] public section

/-! # A Frobenius outer radius for the grounded deletion problem -/

noncomputable section
namespace ThinTrees.Midpoint.SDP
open Matrix

variable {V E G B : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  {P : Program V E G B} {g : V} {σ : E → ℝ} {X : Variables V E}

omit [Fintype E] in
private theorem entry_trace {A : Matrix V V ℝ} (h : A.PosSemidef) (i j : V) :
    |A i j| ≤ A.trace := by
  let v (k : V) : V → ℝ := Pi.single k 1
  have hd (k : V) : A k k ≤ A.trace := Finset.single_le_sum
    (f := fun k => A k k) (fun _ _ => h.diag_nonneg) (Finset.mem_univ k)
  have ha := h.dotProduct_mulVec_nonneg (v i + v j)
  have hs := h.dotProduct_mulVec_nonneg (v i - v j)
  have he : A j i = A i j := h.1.apply i j
  simp only [star_trivial, v, mulVec_add, mulVec_sub, mulVec_single_one, add_dotProduct,
    sub_dotProduct, single_dotProduct, Pi.add_apply, Pi.sub_apply, one_mul,
    col_apply, he] at ha hs
  exact abs_le.mpr ⟨by linarith [hd i,hd j], by linarith [hd i,hd j]⟩

/-- Total budget obtained by pairing the slack with I + 11ᵀ. -/
def budget (P : Program V E G B) : ℝ :=
  (1/2 + P.ε) * Fintype.card E + P.C * ((Fintype.card V:ℝ)-1)

theorem Primal.trace_bound (h : Setup P g) (hx : Primal P σ X) :
    (ground g (slack P σ X)).trace + 2 * (∑ t, X.α t) ≤ 2 * budget P := by
  have hs : ∑ e, pairing g (pair (P.left e) (P.right e)) ≤ 2 * (Fintype.card E : ℝ) := by
    have ht := Finset.sum_le_sum (s := Finset.univ) (f := fun e => pairing g (pair (P.left e) (P.right e)))
      (g := fun _ => (2:ℝ)) (fun e _ => by rw [pairing_pair]; split <;> norm_num)
    simpa [mul_comm] using ht
  have hl : ∑ ij ∈ P.path, pairing g (pair ij.1 ij.2) ≤
      2 * ((Fintype.card V:ℝ)-1) := by
    have ht := Finset.sum_le_sum (s := P.path) (f := fun ij => pairing g (pair ij.1 ij.2))
      (g := fun _ => (2:ℝ)) (fun ij _ => by rw [pairing_pair]; split <;> norm_num)
    rw [Finset.sum_const,nsmul_eq_mul] at ht
    have hp : (P.path.card:ℝ) + 1 ≤ Fintype.card V := by exact_mod_cast h.path_len
    linarith
  have hh : 0 ≤ ∑ e, (selected σ e - X.d e) * pairing g (pair (P.left e) (P.right e)) := by
    refine Finset.sum_nonneg fun e _ => mul_nonneg (sub_nonneg.mpr (hx.hi e)) ?_
    rw [pairing_pair]
    split <;> norm_num
  have ht : (∑ t, X.α t * pairing g (triangle t)) = 2 * (∑ t, X.α t) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    by_cases hd : Distinct t
    · rw [pairing_triangle g hd,mul_comm]
    rw [hx.affine.2 t hd,zero_mul,mul_zero]
  have hp : (ground g (slack P σ X)).trace ≤ pairing g (slack P σ X) := by
    rw [pairing_eq]
    exact le_add_of_nonneg_right (hx.psd _)
  simp only [slack,primalSlack,map_sub,map_add,map_sum,map_smul,smul_eq_mul,ht] at hp ⊢
  have he := P.eps_pos
  unfold budget
  linarith only [hp,hh,mul_le_mul_of_nonneg_left hs (show 0 ≤ 1/2+P.ε by positivity),
    mul_le_mul_of_nonneg_left hl P.coeff_nn]

omit [DecidableEq V] in
theorem Setup.budget_le (h : Setup P g) : budget P ≤ (P.C+1)*Fintype.card V := by
  have hm : (Fintype.card E:ℝ) ≤ Fintype.card V := by exact_mod_cast h.size
  have hε : 1/2 + P.ε ≤ 1 := by linarith [h.eps]
  unfold budget
  linarith only [hm,P.coeff_nn,mul_le_mul_of_nonneg_right hε
    (Nat.cast_nonneg (α := ℝ) (Fintype.card E))]

theorem Setup.block_bounds (h : Setup P g) (hx : Primal P σ X) :
    let D := (P.C+1)*Fintype.card V
    (∀ i j, |ground g (slack P σ X) i j| ≤ 2*D) ∧ (∀ e, |X.d e| ≤ 2*D) ∧
    (∀ t, |X.α t| ≤ 2*D) := by
  intro D
  have : Nonempty V := ⟨g⟩
  have hn : (1:ℝ) ≤ Fintype.card V := by exact_mod_cast (Fintype.card_pos (α := V))
  have h1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le (by linarith [P.coeff_nn]) hn
  have hb : budget P ≤ D := h.budget_le
  have ht := Primal.trace_bound h hx
  have hp := ground_psd g hx.psd
  have ha := Finset.sum_nonneg (s := Finset.univ) (fun t _ => hx.alpha t)
  refine ⟨fun i j => (entry_trace hp i j).trans ?_,?_,?_⟩
  · linarith only [ht,hb,ha]
  · intro e
    rw [abs_of_nonneg (hx.lo e)]
    apply (hx.hi e).trans
    unfold selected
    split <;> linarith
  · intro t
    rw [abs_of_nonneg (hx.alpha t)]
    apply (Finset.single_le_sum (fun s _ => hx.alpha s) (Finset.mem_univ t)).trans
    linarith only [ht,hb,h1,hp.trace_nonneg]

private theorem difference {x y d : ℝ} (hx : |x| ≤ 2*d) (hy : |y| ≤ 2*d) :
    (x-y)^2 ≤ (4*d)^2 := by
  apply sq_le_sq.mpr
  exact (abs_sub _ _).trans ((add_le_add hx hy).trans
    ((show 2*d+2*d = 4*d by ring).le.trans (le_abs_self _)))

private theorem radius_algebra {n m C : ℝ} (hn : 1 ≤ n) (hm : m ≤ n) :
    n*(n*(4*((C+1)*n))^2) + 2*(m*(4*((C+1)*n))^2) + n*(n*n)*(4*((C+1)*n))^2
      ≤ (20*(C+1)*n^3)^2 := by
  have h : n^2+2*m+n^3 ≤ 25*n^4 := by
    nlinarith only [hm, pow_le_pow_right₀ hn (show 2 ≤ 4 by decide),
      pow_le_pow_right₀ hn (show 3 ≤ 4 by decide), pow_le_pow_right₀ hn (show 1 ≤ 4 by decide),
      one_le_pow₀ hn (n:=4)]
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (4*((C+1)*n)))]

theorem Setup.outer (h : Setup P g) (hx : Primal P σ X) :
    distanceSq P σ g X (SDP.center σ) ≤ (outerRadius P)^2 := by
  have : Nonempty V := ⟨g⟩
  have hn : (1:ℝ) ≤ Fintype.card V := by exact_mod_cast (Fintype.card_pos (α := V))
  have hm : (Fintype.card E:ℝ) ≤ Fintype.card V := by exact_mod_cast h.size
  obtain ⟨hx₁,hx₂,hx₃⟩ := h.block_bounds hx
  obtain ⟨hc₁,hc₂,hc₃⟩ := h.block_bounds (h.center σ)
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => difference (hx₁ i j) (hc₁ i j)))
  have hd := Finset.sum_le_sum (s := Finset.univ) (fun e _ => difference (hx₂ e) (hc₂ e))
  have ha := Finset.sum_le_sum (s := Finset.univ) (fun t _ => difference (hx₃ t) (hc₃ t))
  unfold distanceSq
  apply (add_le_add (add_le_add hb (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ)≤2))) ha).trans
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul]
  exact radius_algebra hn hm

end ThinTrees.Midpoint.SDP
