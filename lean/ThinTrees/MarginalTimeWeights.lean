module

public import ThinTrees.MarginalAlgorithm
public import ThinTrees.MinorBits

@[expose] public section

/-! # Binary lengths of the exact marginal weights

The independent incidence columns, augmented by the normalization row,
give an invertible Gram matrix on the support. Applying the principal
minor bounds to this system controls every weight returned by any
basic solver. No bound on the solver's output is assumed here.
-/

noncomputable section
namespace ThinTrees.Marginal
open Finset Matrix Form
variable {m b : ℕ} {x : QVector m} {S : Finset (Label m)} {z : Result m}

def width (a : ℚ) := max a.num.natAbs.size a.den.size

theorem width_bound {a : ℚ} {p q : ℤ} (hq : q ≠ 0) (hp : p.natAbs ≤ 2^b)
    (hd : q.natAbs ≤ 2^b) (he : a = (p:ℚ) / q) : width a ≤ b+1 := by
  rw [← Rat.divInt_eq_div] at he
  have h₁ : a.num.natAbs ≤ 2^b := by
    by_cases h : p = 0
    · subst p
      rw [Rat.divInt_eq_div] at he
      simp [he]
    rw [he]
    exact (Int.natAbs_le_of_dvd_ne_zero (Rat.num_dvd p hq) h).trans hp
  have h₂ : a.den ≤ 2^b := by
    rw [he]
    simpa using (Int.natAbs_le_of_dvd_ne_zero (Rat.den_dvd p q) hq).trans hd
  have hlt : 2^b < (2:ℕ)^(b+1) := by exact Nat.pow_lt_pow_right (by decide) (by omega)
  exact max_le (Nat.size_le.mpr (h₁.trans_lt hlt)) (Nat.size_le.mpr (h₂.trans_lt hlt))

theorem Encoded.bits_le (h : Encoded b x) : bits x ≤ b+1 := by
  refine Finset.sup_le fun i _ => ?_
  obtain ⟨p,q,hq,hp,hd,he⟩ := h i
  exact width_bound (p := p) (q := q) (by omega) hp (by simpa using hd) (by simpa using he)

theorem input_bits (x : QVector m) : Encoded (bits x) x := by
  intro i
  have h : width (x i) ≤ bits x := le_sup (f := fun i => width (x i)) (mem_univ i)
  exact ⟨_,_,(x i).den_pos,
    (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _ |>.trans h)),
    (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _ |>.trans h)),
    (x i).num_div_den.symm⟩

theorem grid (x : QVector m) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 2^(bits x * m) ∧
      ∀ i, Clears d (real x i) ∧ |real x i| ≤ 2^bits x := by
  let d := ∏ i, (x i).den
  have h (i) : width (x i) ≤ bits x := le_sup (f := fun i => width (x i)) (mem_univ i)
  refine ⟨d,prod_pos fun i _ => (x i).den_pos,?_,fun i => ?_⟩
  · rw [pow_mul]
    have hh : d ≤ ∏ _i : Fin m, 2^bits x :=
      prod_le_prod fun i _ => (Nat.size_le.mp ((le_max_right _ _).trans (h i))).le
    simpa using hh
  · have he : ((x i).den:ℝ) * real x i = (x i).num := by
      unfold real
      exact_mod_cast (x i).den_mul_eq_num
    refine ⟨Clears.enlarge (show Clears (x i).den (real x i) from ⟨_,he⟩)
      (dvd_prod_of_mem (fun j => (x j).den) (mem_univ i)),?_⟩
    have hp := (Nat.size_le.mp ((le_max_left _ _).trans (h i))).le
    have hr : |((x i).num:ℝ)| ≤ 2^bits x := by
      rw [← Int.cast_abs,← Int.natCast_natAbs]; exact_mod_cast hp
    rw [← he,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at hr
    exact (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast (x i).den_pos)).trans hr

namespace Basic

def cols (z : Result m) : Matrix (Option (Fin m)) ↥z.support ℝ :=
  Matrix.of fun j T => j.elim 1 (incidence T.val)

def rhs (x : QVector m) (j : Option (Fin m)) : ℝ := j.elim 1 (real x)

def augmented (z : Result m) (x : QVector m) : Matrix (Option ↥z.support) (Option ↥z.support) ℝ :=
  Matrix.of fun i j => i.elim 0 fun u => ∑ e, (cols z e u) * j.elim (rhs x e) (cols z e)

lemma independent (h : Basic x S z) : Function.Injective (cols z).mulVec := by
  let f : ↥z.support ↪ ↥(z.support.image incidence) :=
    ⟨fun i => ⟨incidence i.val,mem_image_of_mem _ i.property⟩,
      fun _ _ he => Subtype.ext (incidence_injective (congrArg Subtype.val he))⟩
  have ha : AffineIndependent ℝ (fun i : ↥z.support => incidence i.val) := h.basic.comp_embedding f
  intro a b he
  have hs : ∑ i, a i = ∑ i, b i := by
    simpa [mulVec,dotProduct,cols] using congrFun he none
  have hv : ∑ i, a i • incidence i.val = ∑ i, b i • incidence i.val := by
    ext e
    simpa [mulVec,dotProduct,cols,Finset.sum_apply,mul_comm] using congrFun he (some e)
  exact funext fun i => ha.eq_of_sum_eq_sum hs hv _ (mem_univ i)

lemma equation (h : Basic x S z) :
    cols z *ᵥ (fun i => (z.weight i.val : ℝ)) = rhs x := by
  funext e
  cases e with
  | none =>
    simpa [cols,mulVec,dotProduct,rhs] using
      (show ∑ i : ↥z.support, (z.weight i.val : ℝ) = 1 by
        rw [← Rat.cast_sum,sum_coe_sort,h.sum,Rat.cast_one])
  | some e =>
    have hh := h.mean e
    rw [← sum_coe_sort] at hh
    simpa [cols,mulVec,dotProduct,rhs,mul_comm] using hh

def gramBits (m b : ℕ) := b*m + ((m+1)+b)

lemma height (z : Result m) (x : QVector m) :
    Height (gramBits m (bits x)) (augmented z x) := by
  obtain ⟨d,hd,hb,hx⟩ := grid x
  have hc (e i) : cols z e i = 0 ∨ cols z e i = 1 := by
    cases e <;> simp [cols,incidence]; tauto
  have hv (e : Option (Fin m)) (i : ↥z.support) (j : Option ↥z.support) :
      let a := (cols z e i) * j.elim (rhs x e) (cols z e)
      Clears d a ∧ |a| ≤ 2^bits x := by
    have h1 : (1:ℝ) ≤ 2^bits x := one_le_pow₀ (by norm_num)
    rcases hc e i with h|h
    · simp [h,Clears.zero]
    simp only [h,one_mul]
    cases j with
    | none =>
      cases e with
      | none => simpa [rhs] using And.intro (Clears.one d) h1
      | some e => exact hx e
    | some i =>
      rcases hc e i with h|h <;> simp [h,Clears.zero,Clears.one,h1]
  refine ⟨d,hd,hb.trans (Nat.pow_le_pow_right (by decide) (by unfold gramBits; omega)),
    ?_,?_⟩
  · intro i j
    cases i with
    | none => exact Clears.zero d
    | some i => exact Clears.sum (s := univ) fun e _ => (hv e i j).1
  · intro i j
    cases i with
    | none => simp [augmented]
    | some i =>
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _),gramBits,pow_add,pow_add]
      refine mul_le_mul (by exact_mod_cast hb) ?_ (abs_nonneg _) (by positivity)
      refine (abs_sum_le_sum_abs _ univ).trans ((sum_le_sum fun e _ => (hv e i j).2).trans ?_)
      rw [sum_const,card_univ,Fintype.card_option,Fintype.card_fin,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.lt_two_pow_self (n:=m+1)).le)
        (by positivity)

def weightBits (m b : ℕ) := minorBits (m+1) (gramBits m b) + 1

theorem weight_width (h : Basic x S z) (hs : z.support.card ≤ max 1 m)
    (T : Label m) (ht : T ∈ z.support) : width (z.weight T) ≤ weightBits m (bits x) := by
  let A := cols z
  let B := (augmented z x).submatrix some some
  have he : B = Aᴴ * A := by ext; simp [B,A,augmented,Matrix.mul_apply]
  have hi : Function.Injective B.mulVec := by
    intro u v huv
    have hu : B *ᵥ (u-v) = 0 := by rw [mulVec_sub,huv,sub_self]
    rw [he,conjTranspose_mul_self_mulVec_eq_zero] at hu
    exact sub_eq_zero.mp (h.independent (hu.trans (mulVec_zero _).symm))
  have hn := (isUnit_iff_isUnit_det B).mp (mulVec_injective_iff_isUnit.mp hi)
  let w := fun i : ↥z.support => (z.weight i.val:ℝ)
  have hr : (fun i => augmented z x (some i) none) = B *ᵥ w := by
    rw [he,← mulVec_mulVec]
    change _ = Aᴴ *ᵥ cols z *ᵥ (fun i => (z.weight i.val : ℝ))
    rw [h.equation]
    ext; simp [augmented,mulVec,dotProduct,A]
  obtain ⟨p,q,hq,hp,hd,hsol⟩ := (height z x).principal_solution some none hn ⟨T,ht⟩
  change (B⁻¹ *ᵥ (fun i => augmented z x (some i) none)) _ = _ at hsol
  rw [hr,mulVec_mulVec,nonsing_inv_mul B hn,one_mulVec] at hsol
  have hm : Fintype.card ↥z.support ≤ m+1 := by rw [Fintype.card_coe]; omega
  have heq : z.weight T = (p:ℚ)/q := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    exact hsol
  refine (width_bound hq hp hd heq).trans ?_
  unfold weightBits minorBits
  gcongr

end Basic
end ThinTrees.Marginal
