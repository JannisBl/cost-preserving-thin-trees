module

public import ThinTrees.Marked

@[expose] public section

/-! # Ball cuts and the choice of intervals in Section 2.5 -/

noncomputable section
namespace ThinTrees.Marked.Instance

variable {I F V : Type} [Fintype I] [DecidableEq I] [DecidableEq F] {M : Instance I F V}

namespace Groups
variable (G : Groups M)

def counted (i : I) (a : ℝ) : Finset I :=
  G.keep.filter fun j => M.r j ≤ M.r i ∧ 64*M.r i ≤ G.R j ∧
    M.d (M.x i) (M.x j) ≤ a ∧ M.d (M.x i) (M.y j) ≤ a

theorem in_top {i : I} (hi : i ∈ G.keep) : i ∈ G.top (M.color i) :=
  (Finset.mem_filter.mp (Finset.mem_filter.mp hi).2.1).1

theorem R_large {i : I} (hi : i ∈ G.keep) : 128 * M.r i < G.R i :=
  (Finset.mem_filter.mp (Finset.mem_filter.mp hi).2.1).2

theorem self_counted (h : M.Geometry) {i : I} (hi : i ∈ G.keep) {a : ℝ}
    (ha : 7*M.r i ≤ a) : i ∈ G.counted i a := by
  have hp := h.r_pos i
  exact Finset.mem_filter.mpr ⟨hi, le_rfl, by linarith [G.R_large hi],
    by rw [h.diag]; linarith, by linarith [h.short i]⟩

theorem counted_mono (i : I) : Monotone (G.counted i) := by
  intro a b hab j hj
  obtain ⟨hj', hr, hR, hx, hy⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨hj', hr, hR, hx.trans hab, hy.trans hab⟩

/-- A counted centre witnesses many outside bottom records of its own colour. -/
theorem outside (h : M.Geometry) {i j : I} {a : ℝ} (ha : a ≤ 8 * M.r i)
    (hj : j ∈ G.counted i a) :
    (G.bot (M.color j)).card ≤ 2 * (M.whole (M.color j) (M.ball (M.x i) a) false).card := by
  obtain ⟨hkeep, hr, hR, hx, _⟩ := Finset.mem_filter.mp hj
  have hp := h.r_pos i
  have ht := G.in_top hkeep
  have hcnt := ((G.median _ _ ht).2.resolve_left (by linarith : G.R j ≠ 0)).2
  refine hcnt.trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
  intro k hk
  obtain ⟨hb, hd⟩ := Finset.mem_filter.mp hk
  have hrk : M.r k ≤ M.r j := G.largest _ j ht k hb
  have hfar : a < M.d (M.x i) (M.x k) := by
    have tri := h.tri (M.x j) (M.x i) (M.x k)
    rw [h.symm (M.x j) (M.x i)] at tri
    linarith
  have hy : a < M.d (M.x i) (M.y k) := by
    have tri₁ := h.tri (M.x j) (M.x i) (M.x k)
    have tri₂ := h.tri (M.x i) (M.y k) (M.x k)
    rw [h.symm (M.x j) (M.x i)] at tri₁
    rw [h.symm (M.y k) (M.x k)] at tri₂
    linarith [h.short k]
  exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hb).1, by simp [ball, hfar.not_ge],
    by simp [ball, hy.not_ge]⟩

theorem minority_count (h : M.Geometry) {i : I} {a : ℝ} (ha : a ≤ 8 * M.r i) (f : F) :
    ((G.counted i a).filter (fun j => M.color j = f)).card ≤
      2 * M.minority f (M.ball (M.x i) a) := by
  let S := (G.counted i a).filter fun j => M.color j = f
  rcases S.eq_empty_or_nonempty with hs | ⟨j, hj⟩
  · change S.card ≤ _
    simp [hs]
  obtain ⟨hj', rfl⟩ := Finset.mem_filter.mp hj
  have hs : S ⊆ M.whole (M.color j) (M.ball (M.x i) a) true := by
    intro k hk
    obtain ⟨hcount, hc⟩ := Finset.mem_filter.mp hk
    obtain ⟨_, _, _, hx, hy⟩ := Finset.mem_filter.mp hcount
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩,
      by simp [ball, hx], by simp [ball, hy]⟩
  have ht : S ⊆ G.top (M.color j) := by
    intro k hk
    obtain ⟨hcount, hc⟩ := Finset.mem_filter.mp hk
    rw [← hc]
    exact G.in_top (Finset.mem_filter.mp hcount).1
  have h₁ := Finset.card_le_card hs
  have h₂ := (Finset.card_le_card ht).trans ((G.sizes _).1.trans (G.outside h ha hj'))
  change S.card ≤ 2 * min _ _
  omega

/-- Lower bound for each queried ball cut. -/
theorem ball_cut [Fintype F] (h : M.Geometry) {C₀ : ℝ} (hb : M.BallTests C₀)
    {i : I} {a : ℝ} (ha : 7 * M.r i ≤ a) (ha' : a ≤ 8 * M.r i) :
    Real.sqrt (G.counted i a).card ≤
      Real.sqrt 2 * (C₀ * M.A (M.ball (M.x i) a) / M.κ) := by
  let s := M.ball (M.x i) a
  have hcount := Finset.sum_le_sum (s := Finset.univ) fun f _ => G.minority_count h ha' f
  rw [Finset.sum_card_fiberwise_eq_card_filter, Finset.filter_true_of_mem
    (fun _ _ => Finset.mem_univ _), ← Finset.mul_sum] at hcount
  have hr : ((G.counted i a).card : ℝ) ≤ 2 * ∑ f, (M.minority f s : ℝ) := by exact_mod_cast hcount
  refine (Real.sqrt_le_sqrt hr).trans ?_
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  refine mul_le_mul_of_nonneg_left (le_trans ?_
    (hb (M.x i) a (by linarith [h.r_pos i]))) (Real.sqrt_nonneg _)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have hh := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
    (fun f _ => Real.sqrt_nonneg (M.minority f s))
  simpa only [Real.sq_sqrt (Nat.cast_nonneg _)] using hh


def level (i : I) := Nat.log 2 ⌊G.R i / M.r i⌋₊

theorem level_eq (h : M.Geometry) {i : I} (hi : i ∈ G.keep) :
    G.R i = (2:ℝ)^(G.level i) * M.r i ∧
      G.level i ≤ Nat.log 2 (G.group (M.color i) (G.R i)).card := by
  obtain ⟨hbig, hkeep⟩ := (Finset.mem_filter.mp hi).2
  have hR : G.R i ∈ G.radii (M.color i) := Finset.mem_image_of_mem _ hbig
  obtain ⟨k, hk⟩ := (G.R_info h hR).2
  obtain ⟨j, hj⟩ := h.dyadic i
  have hjk : j ≤ k := (zpow_le_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
    (by linarith [G.R_large hi, h.r_pos i])
  have heq : G.R i / M.r i = (↑((2:ℕ)^(k-j).toNat) : ℝ) := by
    rw [hk, hj, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, Int.toNat_of_nonneg (by omega),
      zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0)]
  unfold level
  rw [heq, Nat.floor_natCast, Nat.log_pow (by decide)]
  rw [Nat.cast_pow, Nat.cast_ofNat] at heq
  constructor
  · exact (div_eq_iff (h.r_pos i).ne').mp heq
  · apply Nat.le_log_of_pow_le (by decide)
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_pow, Nat.cast_ofNat, ← heq]
    exact (div_le_iff₀ (h.r_pos i)).mpr hkeep

def width (n : ℕ) : ℝ := 1 / (100 * (1 + (n:ℝ))^2)

theorem width_pos (n : ℕ) : 0 < width n := by unfold width; positivity

theorem sum_width (n : ℕ) : (∑ j ∈ Finset.range n, width j) < 1 := by
  suffices (∑ j ∈ Finset.range n, width j) ≤ 1/50 - 1/(50 * (1+(n:ℝ))) by
    linarith [show 0 < 1/(50 * (1+(n:ℝ))) by positivity]
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have hs : width n ≤ 1 / (50 * (1+(n:ℝ))) - 1 / (50 * (1+((n:ℝ)+1))) := by
      unfold width
      field_simp
      linarith
    linarith

def index (i : I) (u : ℝ) := min (G.level i) (Nat.log 2 (G.counted i u).card)

structure Window (i : I) (u : ℝ) (n : ℕ) : Prop where
  lo : 7 * M.r i ≤ u
  hi : u + width n * M.r i ≤ 8 * M.r i
  upper : n ≤ G.level i
  enough : 2^n ≤ (G.counted i u).card
  stop : n < G.level i → (G.counted i (u + width n * M.r i)).card < 2^(n+1)

/-- Advancing the lower endpoint increases the index by at least one.
The sum of all previously visited widths is dominated by the full prefix. -/
theorem choose_interval (h : M.Geometry) {i : I} (hi : i ∈ G.keep) :
    ∃ u n, G.Window i u n := by
  have hp := h.r_pos i
  have hgo (k : ℕ) (u : ℝ) (hu : 7 * M.r i ≤ u)
      (hu' : u ≤ 7 * M.r i + (∑ j ∈ Finset.range (G.index i u), width j) * M.r i)
      (hk : G.level i ≤ k + G.index i u) : ∃ v n, G.Window i v n := by
    induction k generalizing u
    all_goals
      let n := G.index i u
      have hle : n ≤ G.level i := min_le_left _ _
      have hcnt : 2^n ≤ (G.counted i u).card := by
        have hpos := Finset.card_pos.mpr ⟨i, G.self_counted h hi hu⟩
        exact (Nat.le_log_iff_pow_le (by decide : 1 < 2) hpos.ne').mp (min_le_right _ _)
      have hnext : u + width n * M.r i ≤
          7 * M.r i + (∑ j ∈ Finset.range (n+1), width j) * M.r i := by
        rw [Finset.sum_range_succ]
        change u ≤ 7 * M.r i + (∑ j ∈ Finset.range n, width j) * M.r i at hu'
        linarith
      have hhu : u + width n * M.r i ≤ 8 * M.r i := by
        linarith only [hnext, mul_lt_mul_of_pos_right (sum_width (n+1)) hp]
      by_cases hstop : n < G.level i →
          (G.counted i (u + width n * M.r i)).card < 2^(n+1)
      · exact ⟨u, n, hu, hhu, hle, hcnt, hstop⟩
      push Not at hstop
      have hinc : n+1 ≤ G.index i (u + width n * M.r i) :=
        le_min hstop.1 (Nat.le_log_of_pow_le (by decide) hstop.2)
    · omega
    · rename_i k ih
      apply ih (u + width n * M.r i)
      · exact hu.trans (le_add_of_nonneg_right (mul_nonneg (width_pos n).le hp.le))
      · refine hnext.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hp.le))
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hinc)
          (fun j _ _ => (width_pos j).le)
      · omega
  exact hgo (G.level i) _ le_rfl (le_add_of_nonneg_right
    (mul_nonneg (Finset.sum_nonneg fun j _ => (width_pos j).le) hp.le)) (by omega)

end Groups
end ThinTrees.Marked.Instance
