module

public import ThinTrees.MarkedIntegral

@[expose] public section

/-! # Charge one class, then partition by residue and the cap flag -/

noncomputable section
open MeasureTheory
namespace ThinTrees.Marked.Instance.Groups

variable {I F V : Type} [Fintype I] [DecidableEq I] [DecidableEq F] [Fintype F]
  {M : Instance I F V} {G : Groups M} {n : ℕ} {S T : Finset I}

/-- At level n, charge only those groups for which n ≤ log₂ of the original size. -/
def bill (G : Groups M) (n : ℕ) : ℝ :=
  ∑ f, ∑ R ∈ G.radii f with n ≤ Nat.log 2 (G.group f R).card, R

theorem bill_nn (G : Groups M) (h : M.Geometry) (n : ℕ) : 0 ≤ G.bill n :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ hr =>
    (G.R_info h (Finset.mem_filter.mp hr).1).1.le

namespace Batch
variable (B : Batch G n S)

/-- A group is assigned at most once in a class, and only at an eligible level. -/
theorem assigned_bound (h : M.Geometry) (ht : B.Chosen T) :
    (∑ i ∈ T, ∑ q ∈ B.assigned T i, q.2) ≤ G.bill n := by
  classical
  have hd : (↑T : Set I).PairwiseDisjoint (B.assigned T) :=
    fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ hi hj => hne (B.unique_owner h ht hi hj)
  unfold bill
  rw [← Finset.sum_biUnion hd, Finset.sum_sigma']
  refine Finset.sum_le_sum_of_injOn (fun q => ⟨q.1, q.2⟩) ?_ ?_ (by intros; exact le_rfl) ?_
  · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ heq
    simpa using heq
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hi).1
    have hkeep := B.sub (ht.1 hj)
    have hbig := (Finset.mem_filter.mp hkeep).2.1
    exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem _ hbig,
        (B.win j (ht.1 hj)).upper.trans (G.level_eq h hkeep).2⟩⟩
  · intro q hq _
    exact (G.R_info h (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).2).1).1.le

include B in
/-- One class costs O((1+n)²) times the decaying length term and the represented
group radii. This includes the rejected marks. -/
theorem batch_cost {K : Type} [Fintype K] (h : M.Geometry)
    {C₀ : ℝ} (hC : 0 ≤ C₀) (hb : M.BallTests C₀) (A : Copies M K) :
    (∑ i ∈ S, M.r i) ≤ 3200 * (1 + (n:ℝ))^2 *
      ((Real.sqrt 2 * C₀ * (M.D / M.κ)) / Real.sqrt (2^n) + G.bill n) := by
  obtain ⟨T, ht, hT⟩ := B.select h
  have hlength := Finset.sum_le_sum (s := T) fun i _ => B.active_length h ht i
  simp only [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib] at hlength
  have hint := B.integrate h hC hb A ht
  have hvol : ∑ i ∈ T, volume.real (B.active T i) ≤
      Real.sqrt 2 * C₀ * (M.D / M.κ) / Real.sqrt (2^n) := by
    rw [le_div_iff₀ (by positivity)]
    rw [mul_comm, ← mul_div_assoc, ← div_mul_eq_mul_div]
    exact hint
  let a := Real.sqrt 2 * C₀ * (M.D / M.κ) / Real.sqrt (2^n)
  have h₀ : 0 ≤ a := by
    have := h.κ_pos
    have := h.D_nonneg
    unfold a
    positivity
  have hcost : width n * (∑ i ∈ S, M.r i) ≤ 32 * (a + G.bill n) := by
    change _ ≤ a at hvol
    linarith only [mul_le_mul_of_nonneg_left hT (width_pos n).le, hlength,
      B.assigned_bound h ht, hvol, h₀]
  unfold width at hcost
  rw [one_div, inv_mul_le_iff₀ (by positivity)] at hcost
  exact hcost.trans (by unfold a; exact le_of_eq (by ring))

end Batch

/-- At fixed index n, the residue gap 2^(2n+40) pays all three separation
requirements on a class. -/
theorem scale_gap {r s : ℝ} (hr : 0 < r) (hs : 2^(2*n+40) * r ≤ s) :
    140 * r ≤ β n * s ∧ 50 * r ≤ s ∧ 2^(n+1) * r ≤ s := by
  have he : (1 + (n:ℝ)) ≤ 2^n := by
    clear hs
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ, Nat.cast_succ]; linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hh : 50 ≤ (2:ℝ)^(2*n+40) := by
    exact le_trans (by norm_num : (50:ℝ) ≤ 2^6)
      (pow_le_pow_right₀ (by norm_num) (by omega))
  refine ⟨?_, (mul_le_mul_of_nonneg_right hh hr.le).trans hs,
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hr.le).trans hs⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (β_pos n).le)
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hr.le
  unfold β width
  rw [pow_add, mul_comm 2 n, pow_mul]
  field_simp
  linarith only [pow_le_pow_left₀ (by positivity) he 2, sq_nonneg ((2:ℝ)^n)]

def residue (n : ℕ) (z : ℤ) : Fin (2*n+40) :=
  ⟨(z % (2*n+40)).toNat, by
    have hp : 0 < 2 * (n:ℤ) + 40 := by omega
    rw [Int.toNat_lt (Int.emod_nonneg z hp.ne')]
    simpa using Int.emod_lt_of_pos z hp⟩

theorem residue_gap {j k : ℤ} (h : residue n j = residue n k) (hlt : (2:ℝ)^j < 2^k) :
    (2:ℝ)^(2*n+40) * 2^j ≤ 2^k := by
  have hp : 0 < 2 * (n:ℤ) + 40 := by omega
  have hh : j ≡ k [ZMOD (2*n+40)] := by
    unfold Int.ModEq
    have he := congrArg (fun z => (z.val:ℤ)) h
    simpa only [residue, Int.toNat_of_nonneg (Int.emod_nonneg j hp.ne'),
      Int.toNat_of_nonneg (Int.emod_nonneg k hp.ne')] using he
  have htwo : (1:ℝ) < 2 := by norm_num
  have hjk := (zpow_lt_zpow_iff_right₀ htwo).mp hlt
  have hd := Int.le_of_dvd (show 0 < k - j by omega) hh.dvd
  rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
  exact zpow_le_zpow_right₀ htwo.le (by omega)


theorem level_cost {K : Type} [Fintype K] (h : M.Geometry)
    {C₀ : ℝ} (hC : 0 ≤ C₀) (hb : M.BallTests C₀) (A : Copies M K)
    (hsub : S ⊆ G.keep) (u : I → ℝ) (hwin : ∀ i ∈ S, G.Window i (u i) n) :
    ∑ i ∈ S, M.r i ≤ 256000 * (1+(n:ℝ))^3 *
      (Real.sqrt 2 * C₀ * (M.D / M.κ) / Real.sqrt (2^n) + G.bill n) := by
  choose z hz using h.dyadic
  let key' := fun i => (decide (n = G.level i), residue n (z i))
  let piece := fun k => S.filter fun i => key' i = k
  have hex (k : Bool × Fin (2*n+40)) : Nonempty (Batch G n (piece k)) := by
    have hfi : piece k ⊆ S := Finset.filter_subset _ _
    refine ⟨u, hfi.trans hsub, fun i hi => hwin i (hfi hi), ?_, ?_⟩
    · intro i hi j hj hcap
      have he := congrArg Prod.fst ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
      simpa [key', hcap] using he
    · intro i hi j hj hlt
      have he := congrArg Prod.snd ((Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hi).2.symm)
      apply scale_gap (h.r_pos _)
      rw [hz, hz] at hlt ⊢
      exact residue_gap he hlt
  have ht := Finset.sum_le_card_nsmul Finset.univ (fun k => ∑ i ∈ piece k, M.r i)
    (3200 * (1 + (n:ℝ))^2 * (Real.sqrt 2 * C₀ * (M.D / M.κ) / Real.sqrt (2^n) + G.bill n))
    (fun k _ => (hex k).some.batch_cost h hC hb A)
  unfold piece at ht
  rw [Finset.sum_fiberwise, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul] at ht
  refine ht.trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right
  · push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) n, sq_nonneg (n:ℝ)]
  · have := h.D_nonneg
    have := h.κ_pos
    have := G.bill_nn h n
    positivity

/-- Summing the total group cost across classes uses exactly the fourth
power of the logarithm, since a group appears at most 1+log₂ n times. -/
theorem sum_bill (G : Groups M) (h : M.Geometry) (J : Finset ℕ) :
    ∑ n ∈ J, (1 + (n:ℝ))^3 * G.bill n ≤ G.charges := by
  unfold bill charges
  simp only [Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro f _
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro R hr
  let k := Nat.log 2 (G.group f R).card
  have hR := (G.R_info h hr).1
  simp only [mul_ite, mul_zero, ← Finset.sum_filter]
  have hs : J.filter (fun n => n ≤ k) ⊆ Finset.range (k+1) := by
    intro j hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)).trans ?_
  have hh := Finset.sum_le_card_nsmul (Finset.range (k+1))
    (fun n => (1 + (n:ℝ))^3 * R) ((1+(k:ℝ))^3 * R) (by
      intro n hn
      have hle : n ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
      gcongr)
  refine hh.trans ?_
  rw [nsmul_eq_mul, Finset.card_range, Nat.cast_succ]
  change _ ≤ R * (1 + (k:ℝ))^4
  exact le_of_eq (by ring)

/-- The other series converges because the degree-three multiplier is
dominated by the exponential decay of the cut contribution. -/
def decay (n : ℕ) : ℝ := (1 + (n:ℝ))^3 / Real.sqrt (2^n)
def lengthConstant : ℝ := ∑' n, decay n

theorem decay_nn (n : ℕ) : 0 ≤ decay n := by unfold decay; positivity
theorem lengthConstant_nn : 0 ≤ lengthConstant := tsum_nonneg decay_nn

theorem sum_decay (J : Finset ℕ) : ∑ n ∈ J, decay n ≤ lengthConstant := by
  let q := (Real.sqrt 2)⁻¹
  have hq : ‖q‖ < 1 := by
    rw [Real.norm_of_nonneg (show 0 ≤ q by unfold q; positivity)]
    apply inv_lt_one_of_one_lt₀
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hs := ((summable_pow_mul_geometric_of_norm_lt_one 3 hq).add
    (summable_geometric_of_norm_lt_one hq)).mul_left (8:ℝ)
  refine Summable.sum_le_tsum J (fun i _ => decay_nn i)
    (Summable.of_nonneg_of_le decay_nn ?_ hs)
  intro n
  have hsqrt : Real.sqrt ((2:ℝ)^n) = (Real.sqrt 2)^n := by
    rw [← Real.sqrt_sq (show 0 ≤ (Real.sqrt 2)^n by positivity), ← pow_mul, mul_comm n,
      pow_mul, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  unfold decay
  rw [hsqrt, div_eq_mul_inv, ← inv_pow]
  change (1 + (n:ℝ))^3 * q^n ≤ 8 * ((n:ℝ)^3 * q^n + q^n)
  rw [← add_one_mul, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by unfold q; positivity)
  rcases n.eq_zero_or_pos with rfl | hn
  · norm_num
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  linarith only [pow_le_pow_left₀ (by positivity) (show 1 + (n:ℝ) ≤ 2*n by linarith) 3]

end ThinTrees.Marked.Instance.Groups
