module

public import ThinTrees.TerminalData

@[expose] public section

/-! # The relative inner ball for de Klerk–Vallentin -/

noncomputable section
namespace ThinTrees.Midpoint.SDP

open Matrix
variable {V E G B : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  {P : Program V E G B} {g : V} {σ : E → ℝ} {X : Variables V E}

omit [DecidableEq V] [Fintype E] in
private theorem norm_nn (x : V → ℝ) : 0 ≤ x ⬝ᵥ x := by
  simp only [dotProduct, ← sq]
  positivity

omit [DecidableEq V] in
theorem Setup.path_bound (h : Setup P g) {x : V → ℝ} (hg : x g = 0) :
    x ⬝ᵥ x ≤ (Fintype.card V : ℝ)^2 * ∑ ij ∈ P.path, (x ij.1 - x ij.2)^2 := by
  let f := fun ij : V × V => (x ij.1 - x ij.2)^2
  let M := Matrix.of fun i j => |x i - x j|
  have hs : Semi M := ⟨fun _ _ => abs_nonneg _, fun i j => abs_sub_comm _ _,
    fun i => by simp [M], fun _ _ _ => abs_sub_le _ _ _⟩
  have he (i : V) : x i ^ 2 ≤ (Fintype.card V : ℝ) * ∑ ij ∈ P.path, f ij := by
    have ht := h.path M hs i g
    simp only [M,Matrix.of_apply,hg,sub_zero] at ht
    have hc := Finset.sum_mul_sq_le_sq_mul_sq P.path (fun _ => (1:ℝ))
      (fun ij => |x ij.1 - x ij.2|)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at hc
    rw [← sq_abs]
    apply (pow_le_pow_left₀ (abs_nonneg _) ht 2).trans
    apply hc.trans
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_of_succ_le h.path_len)) (by positivity)
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ => he i
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,←sq] at ht
  simpa only [dotProduct,←sq] using ht

omit [Fintype E] in
private theorem tri_norm (x : V → ℝ) (t : Triple V) :
    test x (triangle t) ≤ 6 * (x ⬝ᵥ x) := by
  have hn : 0 ≤ x ⬝ᵥ x := norm_nn x
  have hs (i j : V) : (x i-x j)^2 ≤ 2 * (x ⬝ᵥ x) := by
    by_cases hij : i = j
    · rw [hij, sub_self]; nlinarith
    have hu : x i^2 + x j^2 ≤ x ⬝ᵥ x := by
      have ht := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => x k ^ 2)
        (Finset.subset_univ ({i,j} : Finset V)) (fun k _ _ => sq_nonneg _)
      simpa [dotProduct, ←sq, hij] using ht
    nlinarith only [hu, sq_nonneg (x i + x j)]
  simp only [triangle, map_sub, map_add, test_pair]
  linarith only [hs t.1 t.2.1, hs t.2.1 t.2.2, sq_nonneg (x t.1-x t.2.2),hn]

omit [Fintype E] in
private theorem tri_sum (g : V) (x : V → ℝ) (σ : E → ℝ) :
    ∑ t, (center σ).α t * test x (triangle t) ≤
      (12 * innerRadius V * (Fintype.card V : ℝ)^3) * (x ⬝ᵥ x) := by
  have : Nonempty V := ⟨g⟩
  have hsum : ∀ t, (center σ).α t * test x (triangle t) ≤ 12 * innerRadius V * (x ⬝ᵥ x) := by
    intro t
    simp only [center]
    split
    · rw [show 1/(100 * (Fintype.card V : ℝ)^6) = 2 * innerRadius V by
        unfold innerRadius; ring]
      linarith only [mul_le_mul_of_nonneg_left (tri_norm x t) (inner_pos g).le]
    rw [zero_mul]
    exact mul_nonneg (mul_nonneg (by norm_num) (inner_pos g).le) (norm_nn _)
  apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hsum i)).trans
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul,
    Nat.cast_mul]
  exact le_of_eq (by ring)

omit [DecidableEq V] [Fintype E] in
private theorem small (g : V) :
    (12 * innerRadius V * (Fintype.card V : ℝ)^3 + innerRadius V * Fintype.card V) *
      (Fintype.card V : ℝ)^2 ≤ 1 := by
  have : Nonempty V := ⟨g⟩
  have hn : (1:ℝ) ≤ Fintype.card V := by exact_mod_cast (Fintype.card_pos (α := V))
  unfold innerRadius
  field_simp
  nlinarith [pow_le_pow_right₀ hn (show 2 ≤ 3 by decide),
    one_le_pow₀ hn (n:=3)]

theorem Setup.center_margin (h : Setup P g) (σ : E → ℝ) {x : V → ℝ} (hg : x g = 0) :
    innerRadius V * (Fintype.card V : ℝ) * (x ⬝ᵥ x) ≤ test x (slack P σ (center σ)) := by
  let f := fun e => (x (P.left e) - x (P.right e))^2
  let L := ∑ ij ∈ P.path, (x ij.1 - x ij.2)^2
  have hl : 0 ≤ L := by unfold L; positivity
  have he : ∑ e, (selected σ e - (center (V := V) σ).d e) * f e ≤
      (1/2 + P.ε) * (∑ e, f e) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    simp only [center, selected]
    split <;> linarith [P.eps_pos]
  have hh : (12 * innerRadius V * (Fintype.card V : ℝ)^3 + innerRadius V * Fintype.card V) *
      (x ⬝ᵥ x) ≤ P.C * L := by
    have hr := inner_pos g
    apply (mul_le_mul_of_nonneg_left (h.path_bound hg) (by positivity)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((small g).trans h.coeff) hl
  simp only [slack, primalSlack, map_add, map_smul, map_sub, map_sum, smul_eq_mul, test_pair]
  unfold f at he
  unfold L at hh
  linarith only [he,hh,tri_sum g x σ]

/-- All affine perturbations of relative Frobenius norm at most 1/(200n⁶)
preserve the scalar inequalities and the grounded PSD block. -/
theorem Setup.inner (h : Setup P g) (ha : Affine σ X)
    (hc : distanceSq P σ g X (center σ) ≤ (innerRadius V)^2) : Primal P σ X := by
  obtain ⟨hm,hd,ht⟩ := distance_bounds hc
  have hs := inner_small g
  have he (e : E) : 0 ≤ X.d e ∧ X.d e ≤ selected σ e := by
    by_cases hh : σ e = 1
    · have hx := abs_le.mp ((hd e).trans hs)
      simp [center, selected, hh] at hx ⊢
      constructor <;> linarith
    simp [ha.1 e hh, selected, hh]
  refine ⟨ha,fun i => (he i).1,fun i => (he i).2,?_,?_⟩
  · intro t
    change 0 ≤ X.α t
    by_cases hh : Distinct t
    · have ht' := (abs_le.mp (ht t)).1
      simp only [center,ite_eq_left hh] at ht'
      rw [show 1/(100 * (Fintype.card V : ℝ)^6) = 2 * innerRadius V by
        unfold innerRadius; ring] at ht'
      linarith [inner_pos g]
    rw [ha.2 t hh]
  apply cone_of_ground g
  intro x hx
  have hp := (abs_le.mp (perturbed_form (A := ground g (slack P σ X) -
    ground g (slack P σ (center σ))) (inner_pos g).le hm x)).1
  rw [Matrix.sub_mulVec, dotProduct_sub, ground_test_of_zero g _ hx, ground_test_of_zero g _ hx] at hp
  linarith only [hp,h.center_margin σ hx]

theorem Setup.center (h : Setup P g) (σ : E → ℝ) : Primal P σ (SDP.center σ) :=
  h.inner (center_affine σ) (by simp [distanceSq]; positivity)

end ThinTrees.Midpoint.SDP
