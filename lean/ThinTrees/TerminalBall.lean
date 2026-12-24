module

public import ThinTrees.TerminalChart
public import ThinTrees.TerminalRational

@[expose] public section

/-! # A quantitative near-optimal ball for the deletion SDP

Mix a feasible comparison point with the strictly feasible center.
The grounded margin absorbs the changes in all pair and triangle terms.
The same perturbation preserves the scalar bounds and increases the
objective by at most the prescribed error.
-/

noncomputable section
namespace ThinTrees.Midpoint.SDP.Ellipsoid
open Optimization Finset

/-- A common binary exponent for the outer norm and the reciprocal
of the inner radius. The only rational inputs are the path coefficient
and the target error. -/
def exponent (V E : Type) [Fintype V] [Fintype E] (c δ : ℚ) : ℕ :=
  256 + 6 * Fintype.card V + Fintype.card (K V E) + Threshold.width c + Threshold.width δ

variable {V E : Type} {G D : Type*} [Fintype V] [Fintype E]
  {c δ : ℚ} {P : Program V E G D} {g : V} {σ : E → ℝ} {X Y Z : Variables V E}

private theorem outer_le (hc : (c:ℝ) = P.C) (δ : ℚ) :
    2 * ((P.C+1)*Fintype.card V) * (Fintype.card (K V E)+1:ℝ) ≤
      (2:ℝ)^exponent V E c δ := by
  have h := ((Bits.natural 2).mul (((Threshold.width_bits c).add
    (Bits.natural 1)).mul (Bits.natural (Fintype.card V)))).mul
    ((Bits.natural (Fintype.card (K V E))).add (Bits.natural 1))
  have h' := (le_abs_self _).trans (h.mono (c := exponent V E c δ) (by unfold exponent; omega)).abs_le
  rw [← hc]
  exact_mod_cast h'

private def weight (δ : ℚ) : ℚ := min 1 (δ/2)

private theorem weight_pos (hδ : 0 < δ) : 0 < (weight δ : ℝ) := by
  unfold weight
  positivity

private theorem weight_le (δ : ℚ) : (weight δ : ℝ) ≤ 1 := by
  exact_mod_cast (min_le_left 1 (δ/2))

private theorem weight_twice (δ : ℚ) : 2 * (weight δ:ℝ) ≤ δ := by
  exact_mod_cast (show 2 * weight δ ≤ δ by
    unfold weight
    linarith only [min_le_right (1:ℚ) (δ/2)])

private theorem inner_le (g : V) (E : Type) [Fintype E] (c : ℚ) (hδ : 0 < δ) :
    ((2:ℝ)^exponent V E c δ)⁻¹ * (12 * (Fintype.card (K V E):ℝ) + 1) ≤
      (weight δ : ℝ) * innerRadius V := by
  have : Nonempty V := ⟨g⟩
  let n := Fintype.card V
  let d := Fintype.card (K V E)
  let q := weight δ * (1 / (200 * (n:ℚ)^6)) / (12 * (d:ℚ) + 1)
  have hw : Bits (Threshold.width δ + 2) (weight δ) := by
    unfold weight
    rcases min_choice (1:ℚ) (δ/2) with h|h
    · rw [h]; exact (by unfold Bits; decide : Bits 1 1).mono (by omega)
    · rw [h]; exact (Threshold.width_bits δ).div (by unfold Bits; decide : Bits 2 2)
  have hn : Bits (6*n) ((n:ℚ)^6) := by
    have hk (k : ℕ) : Bits ((k+1)*n) ((n:ℚ)^(k+1)) := by
      induction k with
      | zero => simpa using Bits.natural n
      | succ k ih =>
        rw [pow_succ,Nat.succ_mul]
        exact ih.mul (Bits.natural n)
    exact hk 5
  have hq : Bits (exponent V E c δ) q := by
    have ht := (hw.mul ((by unfold Bits; decide : Bits 1 1).div ((by unfold Bits; decide : Bits 200 200).mul hn))).div
      (((by unfold Bits; decide : Bits 12 12).mul (Bits.natural d)).add (by unfold Bits; decide : Bits 1 1))
    exact ht.mono (by unfold exponent n d; omega)
  have hqpos : 0 < (q:ℝ) := by
    have hp := weight_pos hδ
    unfold q n
    push_cast
    positivity
  have hi : (q:ℝ)⁻¹ ≤ (2:ℝ)^exponent V E c δ := by
    exact_mod_cast (le_abs_self _).trans hq.inv.abs_le
  have hh : ((2:ℝ)^exponent V E c δ)⁻¹ ≤ (q:ℝ) := by
    simpa using one_div_le_one_div_of_le (by positivity : 0 < (q:ℝ)⁻¹) hi
  apply (le_div_iff₀ (by positivity : (0:ℝ) < 12 * (Fintype.card (K V E):ℝ) + 1)).mp
  simpa [q,n,d,innerRadius] using hh

private theorem norm_sq_nonneg {I : Type} [Fintype I] (x : I → ℝ) :
    0 ≤ x ⬝ᵥ x := sum_nonneg fun i _ => mul_self_nonneg (x i)

private theorem coord_sq {I : Type} [Fintype I] (x : I → ℝ) (i : I) :
    x i ^ 2 ≤ x ⬝ᵥ x := by
  rw [pow_two]
  exact single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg _) (mem_univ i)

variable [DecidableEq V]

omit [Fintype E] in
private theorem pair_bound (x : V → ℝ) (i j : V) :
    |test x (pair i j)| ≤ 12 * (x ⬝ᵥ x) := by
  rw [test_pair, abs_of_nonneg (sq_nonneg _)]
  nlinarith only [coord_sq x i,coord_sq x j,sq_nonneg (x i + x j),norm_sq_nonneg x]

omit [Fintype E] in
private theorem triangle_bound (x : V → ℝ) (t : Triple V) :
    |test x (triangle t)| ≤ 12 * (x ⬝ᵥ x) := by
  have h (i j : V) : (x i - x j)^2 ≤ 4 * (x ⬝ᵥ x) := by
    nlinarith only [coord_sq x i,coord_sq x j,sq_nonneg (x i + x j)]
  simp only [triangle,map_sub,map_add,test_pair]
  rw [abs_le]
  constructor
  · linarith only [h t.1 t.2.2, sq_nonneg (x t.1 - x t.2.1),
      sq_nonneg (x t.2.1 - x t.2.2), norm_sq_nonneg x]
  · linarith only [h t.1 t.2.1, h t.2.1 t.2.2, sq_nonneg (x t.1 - x t.2.2),norm_sq_nonneg x]

private theorem sum_change {I : Type} [Fintype I] (u v q : I → ℝ)
    {ρ L : ℝ} (hρ : 0 ≤ ρ) (hu : ∀ i, |u i - v i| ≤ ρ) (hq : ∀ i, |q i| ≤ L) :
    (∑ i, u i * q i) - (∑ i, v i * q i) ≤ Fintype.card I * (ρ * L) := by
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ _i : I, ρ * L := by
      refine sum_le_sum fun i _ => ?_
      rw [← sub_mul]
      exact (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_mul (hu i) (hq i) (abs_nonneg _) hρ)
    _ = _ := by simp

private theorem slack_change (P : Program V E G D) (σ : E → ℝ) (x : V → ℝ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hd : ∀ e, |Y.d e - Z.d e| ≤ ρ)
    (ha : ∀ t, |Y.α t - Z.α t| ≤ ρ) :
    test x (slack P σ Z) - test x (slack P σ Y) ≤
      ρ * (12 * (Fintype.card (K V E):ℝ)) * (x ⬝ᵥ x) := by
  have h₁ := sum_change (fun e => selected σ e - Y.d e) (fun e => selected σ e - Z.d e)
    (fun e => test x (pair (P.left e) (P.right e))) hρ
    (fun e => by rw [sub_sub_sub_cancel_left,abs_sub_comm]; exact hd e)
    (fun e => pair_bound x (P.left e) (P.right e))
  have h₂ := sum_change Y.α Z.α (fun t => test x (triangle t)) hρ ha (triangle_bound x)
  simp only [slack,primalSlack,map_add,map_sub,map_smul,map_sum,smul_eq_mul,
    K,Fintype.card_sum,Nat.cast_add]
  linarith only [h₁,h₂]

private def toward (σ : E → ℝ) (X : Variables V E) (μ : ℝ) : Variables V E :=
  ⟨(1-μ) • X.d + μ • (center (V := V) σ).d,
   (1-μ) • X.α + μ • (center (V := V) σ).α⟩

private def coords (Z : Variables V E) : K V E → ℝ := Sum.elim Z.d Z.α

private theorem toward_bound (h : Setup P g) (hc : (c:ℝ) = P.C) (hx : Primal P σ X)
    (hδ : 0 < δ) :
    let z := coords (toward σ X (weight δ))
    z ⬝ᵥ z ≤ ((2:ℝ)^exponent V E c δ)^2 := by
  intro z
  let L := 2 * ((P.C+1)*Fintype.card V)
  let μ : ℝ := weight δ
  have hμ : 0 ≤ μ := (weight_pos hδ).le
  have hμ' : 0 ≤ 1 - μ := sub_nonneg.mpr (weight_le δ)
  have haux (x y : ℝ) (hx : |x| ≤ L) (hy : |y| ≤ L) : |(1-μ)*x + μ*y| ≤ L := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hμ',abs_of_nonneg hμ]
    linarith only [mul_le_mul_of_nonneg_left hx hμ',mul_le_mul_of_nonneg_left hy hμ]
  obtain ⟨_,hd,ha⟩ := h.block_bounds hx
  obtain ⟨_,hcd,hca⟩ := h.block_bounds (h.center σ)
  have hz (j : K V E) : |z j| ≤ L := by
    rcases j with e|t
    · exact haux _ _ (hd e) (hcd e)
    · exact haux _ _ (ha t) (hca t)
  have hL : 0 ≤ L := by have := P.coeff_nn; unfold L; positivity
  calc
    z ⬝ᵥ z ≤ ∑ _j : K V E, L^2 := by
      refine sum_le_sum fun j _ => ?_
      rw [← sq]
      exact sq_le_sq.mpr ((hz j).trans (le_abs_self _))
    _ = Fintype.card (K V E) * L^2 := by simp
    _ ≤ (L * (Fintype.card (K V E)+1:ℝ))^2 := by
      conv_rhs => rw [mul_pow]
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      nlinarith only [Nat.cast_nonneg (α := ℝ) (Fintype.card (K V E)),
        sq_nonneg (Fintype.card (K V E):ℝ)]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (outer_le hc δ) _

private theorem perturb (h : Setup P g) (hx : Primal P σ X)
    {μ ρ : ℝ} (hμ : 0 ≤ μ) (hμ' : μ ≤ 1) (hρ : 0 ≤ ρ)
    (hbudget : ρ * (12 * (Fintype.card (K V E):ℝ) + 1) ≤ μ * innerRadius V)
    (hy : Affine σ Y) (hd : ∀ e, |Y.d e - (toward σ X μ).d e| ≤ ρ)
    (ha : ∀ t, |Y.α t - (toward σ X μ).α t| ≤ ρ) : Primal P σ Y := by
  have : Nonempty V := ⟨g⟩
  have hn : (1:ℝ) ≤ Fintype.card V := by exact_mod_cast (Fintype.card_pos (α := V))
  have hr : ρ ≤ μ * innerRadius V := by
    exact (le_mul_of_one_le_right hρ (by simp; positivity : (1:ℝ) ≤
      12 * (Fintype.card (K V E):ℝ) + 1)).trans hbudget
  have hsmall := hr.trans (mul_le_mul_of_nonneg_left (inner_small g) hμ)
  have h0 := sub_nonneg.mpr hμ'
  have he (e : E) : 0 ≤ Y.d e ∧ Y.d e ≤ selected σ e := by
    by_cases hs : σ e = 1
    · have ht := abs_le.mp (hd e)
      have hle := hx.hi e
      simp only [toward,Pi.add_apply,Pi.smul_apply,smul_eq_mul,center,selected,
        ite_eq_left hs] at ht hle ⊢
      constructor
      · linarith only [hμ,hsmall,ht.1,mul_nonneg h0 (hx.lo e)]
      · linarith only [hμ,hsmall,ht.2,mul_le_mul_of_nonneg_left hle h0]
    · simp [hy.1 e hs,selected,hs]
  refine ⟨hy,fun e => (he e).1,fun e => (he e).2,?_,?_⟩
  · intro t
    change 0 ≤ Y.α t
    by_cases ht : Distinct t
    · have hu := (abs_le.mp (ha t)).1
      simp only [toward,Pi.add_apply,Pi.smul_apply,smul_eq_mul,center,ite_eq_left ht] at hu
      rw [show 1/(100 * (Fintype.card V:ℝ)^6) = 2 * innerRadius V by
        unfold innerRadius; ring] at hu
      linarith only [hρ,hr,hu,mul_nonneg h0 (hx.alpha t)]
    · exact (hy.2 t ht).symm.le
  · apply cone_of_ground g
    intro x hxg
    have hl := slack_change P σ x hρ hd ha
    have hm : test x (slack P σ (toward σ X μ)) =
        (1-μ) * test x (slack P σ X) + μ * test x (slack P σ (center σ)) := by
      rw [slack,toward,slack_mix σ P _ _ _ _ (by ring),map_add,map_smul,map_smul,
        smul_eq_mul,smul_eq_mul]
      rfl
    have huse : ρ * (12 * (Fintype.card (K V E):ℝ)) ≤ μ * innerRadius V * Fintype.card V := by
      refine le_trans ?_ (le_mul_of_one_le_right (hρ.trans hr) hn)
      linarith only [hbudget,hρ]
    linarith only [hl,hm,mul_le_mul_of_nonneg_right huse (norm_sq_nonneg x),
      mul_nonneg h0 (hx.psd x), mul_le_mul_of_nonneg_left (h.center_margin σ hxg) hμ]

private theorem cost_bound (h : Setup P g) (hunit : ∑ e, P.p e = 1)
    (hx : Primal P σ X) (hδ : 0 < δ) {ρ : ℝ}
    (hr : ρ ≤ (weight δ : ℝ) * innerRadius V)
    (hd : ∀ e, |Y.d e - (toward σ X (weight δ)).d e| ≤ ρ) :
    bill P.p Y.d ≤ bill P.p X.d + δ := by
  have hμ := (weight_pos hδ).le
  have hsmall := hr.trans (mul_le_mul_of_nonneg_left (inner_small g) hμ)
  have he (e : E) : Y.d e ≤ X.d e + δ := by
    have hi : (center (V := V) σ).d e ≤ 1 := by
      refine ((h.center σ).hi e).trans ?_
      unfold selected
      split <;> norm_num
    have hh := (abs_le.mp (hd e)).2
    simp only [toward,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hh
    linarith only [hh,hμ,hsmall,weight_twice δ,mul_nonneg hμ (hx.lo e),
      mul_le_mul_of_nonneg_left hi hμ]
  have hs := sum_le_sum (s := univ) fun e _ => mul_le_mul_of_nonneg_left (he e) (P.prize_nn e)
  simpa only [bill,mul_add,sum_add_distrib,← sum_mul,hunit,one_mul] using hs

/-- The near-optimal sublevel set contains a ball in the rational
ellipsoid coordinates, with a common exponent for both radii. -/
theorem ball (h : Setup P g) (hunit : ∑ e, P.p e = 1) (hc : (c:ℝ) = P.C)
    (hδ : 0 < δ) (hx : Primal P σ X) :
    ∃ z : K V E → ℝ, z ⬝ᵥ z ≤ ((2:ℝ)^exponent V E c δ)^2 ∧
      ∀ w : K V E → ℝ, (w-z) ⬝ᵥ (w-z) ≤ (((2:ℝ)^exponent V E c δ)⁻¹)^2 →
        Primal P σ (decode σ w) ∧ bill P.p (decode σ w).d ≤ bill P.p X.d + δ := by
  let Z := toward σ X (weight δ)
  let z := coords Z
  let ρ := ((2:ℝ)^exponent V E c δ)⁻¹
  have hr : 0 ≤ ρ := by unfold ρ; positivity
  have hb := inner_le g E c hδ
  have hcap : ρ ≤ (weight δ:ℝ) * innerRadius V := by
    exact (le_mul_of_one_le_right hr (by simp; positivity : (1:ℝ) ≤
      12 * (Fintype.card (K V E):ℝ) + 1)).trans hb
  refine ⟨z,toward_bound h hc hx hδ,?_⟩
  intro w hw
  have hw' (i : K V E) : |w i - z i| ≤ ρ := by
    rw [← abs_of_nonneg hr]
    exact sq_le_sq.mp ((coord_sq (w-z) i).trans hw)
  have hd (e : E) : |(decode σ w).d e - Z.d e| ≤ ρ := by
    by_cases hs : σ e = 1
    · simpa only [decode,hs,ite_true,z,coords,Sum.elim_inl] using hw' (.inl e)
    · simp [decode,Z,toward,center,selected,hs,hx.affine.1 e hs,hr]
  have ha (t : Triple V) : |(decode σ w).α t - Z.α t| ≤ ρ := by
    by_cases ht : Distinct t
    · simpa only [decode,ht,ite_true,z,coords,Sum.elim_inr] using hw' (.inr t)
    · simp [decode,Z,toward,center,ht,hx.affine.2 t ht,hr]
  exact ⟨perturb h hx (weight_pos hδ).le (weight_le δ) hr hb (decode_affine σ w) hd ha,
    cost_bound h hunit hx hδ hcap hd⟩

end ThinTrees.Midpoint.SDP.Ellipsoid
