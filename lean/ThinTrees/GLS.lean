module

public import ThinTrees.MarginalOracle
public import PortedSDP.EllipsoidCover
public import PortedSDP.EllipsoidSize

@[expose] public section

/-! # A rational ellipsoid controller for marginal separation

The controller reads the rows in reverse chronological order. We use the
rounded central cut, shape bounds and volume estimates of SmoothedSDP.
An oracle can choose different violated rows on repeated visits to the
same center. We therefore repeat the covering argument on the actual
transcript, using the per-step theorem `advance`.
-/

noncomputable section
namespace ThinTrees.Marginal.GLS
open SmoothedSDP SmoothedSDP.Ellipsoid Matrix

variable {m b B : ℕ}

/-- The logarithmic outer and inner radii are both bounded by the
same polynomial in dimension and row size. -/
def SmallBall (k : ℕ) : Prop :=
  ∀ {m b : ℕ} (F : Finset (QVector m)),
    (∀ a ∈ F, Encoded b a ∧ a ≠ 0) →
    (∃ c : EdgeVec m, ∀ a ∈ F, 1 ≤ cost c (real a)) →
    ∃ z : EdgeVec m, z ⬝ᵥ z ≤ ((2:ℝ)^((m + b + 2)^k))^2 ∧
      ∀ w : EdgeVec m, (w-z) ⬝ᵥ (w-z) ≤ (((2:ℝ)^((m + b + 2)^k))⁻¹)^2 →
        ∀ a ∈ F, 1 ≤ cost w (real a)

/-- The normal points out of the half-space aᵀw ≥ 1. -/
def state (B : ℕ) : List (QVector m) → State (Fin m)
  | [] => initial (Fin m) B
  | a :: A => update B (state B A) (-a)

/-- Pad by zeros beyond the last possible useful query. -/
def center (B : ℕ) (A : List (QVector m)) : QVector m :=
  if A.length ≤ steps m B then (state B A).z else 0

theorem bounds [NeZero m] (A : List (QVector m)) (h : A.length ≤ steps m B) :
    Bounds B A.length (state B A) := by
  induction A with
  | nil => exact start_bounds _ _
  | cons a A ih =>
    have ht : A.length ≤ steps m B := Nat.le_of_succ_le h
    exact (advance (-a) (ih ht) (by simpa)).1

theorem center_size (A : List (QVector m)) :
    Encoded (stateBits m B) (center B A) := by
  intro i
  have : NeZero m := ⟨Nat.ne_of_gt (Nat.zero_le i.val |>.trans_lt i.isLt)⟩
  have hs : ratBinarySize (center B A i) ≤ stateBits m B := by
    unfold center
    split
    · rename_i h
      cases A with
      | nil =>
        change ratBinarySize 0 ≤ stateBits m B
        have hz : BoundedRational 0 ((0 : ℚ) : ℝ) := by
          rw [Rat.cast_zero]; exact BoundedRational.zero _
        exact hz.bits.trans (by unfold stateBits precision; omega)
      | cons a A =>
        have hc := (bounds (B := B) (a :: A) h).center i
        have he : 2 * upper B (a :: A).length ≤ (2 : ℝ) ^ (height B + steps m B + 1) := by
          rw [upper, ← pow_succ']
          exact pow_le_pow_right₀ (by norm_num) (by omega)
        have hq : |(state B (a :: A)).z i| ≤ (2 : ℚ) ^ (height B + steps m B + 1) := by
          unfold embed at hc
          exact_mod_cast hc.trans he
        simp only [state, update, Fintype.card_fin] at hq ⊢
        exact round_size hq
    · change ratBinarySize 0 ≤ stateBits m B
      have hz : BoundedRational 0 ((0 : ℚ) : ℝ) := by
        rw [Rat.cast_zero]; exact BoundedRational.zero _
      exact hz.bits.trans (by unfold stateBits precision; omega)
  let q := center B A i
  change ratBinarySize q ≤ stateBits m B at hs
  unfold ratBinarySize at hs
  exact ⟨q.num, q.den, q.den_pos,
    (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (by omega)),
    (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (by omega)),
    q.num_div_den.symm⟩

/-- A single explicit power bounds both the number and the bit size
of the queries, including all rounding overhead. -/
theorem uniform_bound (m b k : ℕ) :
    stateBits m ((m + b + 2)^k) ≤ budget (k + 26) m b := by
  let n := m + b + 2
  have hn : 2 ≤ n := by unfold n; omega
  have hm : m ≤ n := by unfold n; omega
  have hB : 1 ≤ n ^ k := Nat.one_le_pow k n (by omega)
  have hn2 : n ≤ n * n := by nlinarith
  have hBm : n^k * m ≤ n^k * n^2 := Nat.mul_le_mul_left _ (by rw [pow_two]; omega)
  have hBmm : n^k * m * m ≤ n^k * n^2 := by rw [mul_assoc, pow_two]; gcongr
  have hB' : n^k ≤ n^k * n^2 := Nat.le_mul_of_pos_right _ (by positivity)
  have hm' : m ≤ n^k * n^2 := by nlinarith only [hm, hn2, hB, Nat.mul_le_mul_right (n^2) hB]
  have hmm : m * m ≤ n^k * n^2 := by
    exact (Nat.mul_le_mul hm hm).trans (by rw [← pow_two]; exact Nat.le_mul_of_pos_left _ hB)
  change stateBits m (n^k) ≤ n^(k + 26)
  calc
    _ ≤ n^k * n^2 * 2^24 := by
      unfold stateBits precision height steps periods height
      linarith only [hBm, hBmm, hB', hm', hmm, hB]
    _ ≤ n^k * n^2 * n^24 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _)
    _ = _ := by rw [← pow_add, ← pow_add, Nat.add_assoc]

private def potential (m B t : ℕ) :=
  (1 - (eta m : ℝ) / 32)^t * ((2 : ℝ)^height B)^m

private theorem potential_succ (m B t : ℕ) :
    potential m B (t+1) = (1 - (eta m : ℝ) / 32) * potential m B t := by
  rw [potential, pow_succ', mul_assoc, potential]

private def disk (B : ℕ) (z w : EdgeVec m) : Prop :=
  (w-z) ⬝ᵥ (w-z) ≤ (((2:ℝ)^B)⁻¹)^2

/-- A surviving ball would force a larger determinant than the contraction
bound at the specified stopping time. -/
private theorem shorter [NeZero m] {A : List (QVector m)} {z : EdgeVec m}
    (ht : A.length ≤ steps m B)
    (hd : (realMat (state B A).A).det ≤ potential m B A.length)
    (hi : ∀ w, disk B z w → Inside (state B A) w) :
    A.length < steps m B := by
  apply lt_of_le_of_ne ht
  intro heq
  rw [heq] at hd
  have hv := volume (b := B) (NeZero.pos m) (potential m B)
    (by simp [potential]) (fun t _ => (potential_succ m B t).le)
  have hb := ball_det (z := z) (r := ((2:ℝ)^B)⁻¹)
    (bounds A ht).pd (by positivity) hi
  rw [Fintype.card_fin] at hb
  exact (hd.trans_lt hv).not_ge hb

private theorem cut {a c : QVector m} {w : EdgeVec m}
    (hc : cost (real c) (real a) < 1) (hw : 1 ≤ cost w (real a)) :
    embed (-a) ⬝ᵥ (w - embed c) < 0 := by
  have he : embed (-a) = -real a := by ext; simp [embed,real]
  rw [he, neg_dotProduct, dotProduct_sub, dotProduct_comm _ w,
    dotProduct_comm _ (embed c)]
  exact neg_neg_of_pos (sub_pos.mpr (hc.trans_le hw))

/-- Contraction and containment are simultaneous invariants, even if
the choice of each row depends on the entire transcript. -/
private theorem survive [NeZero m] {A : List (QVector m)} {z : EdgeVec m}
    (hz : z ⬝ᵥ z ≤ ((2:ℝ)^B)^2) (tr : Transcript (center B) A)
    (hf : ∀ a ∈ A, a ≠ 0 ∧ ∀ w, disk B z w → 1 ≤ cost w (real a)) :
    A.length < steps m B ∧
    (realMat (state B A).A).det ≤ potential m B A.length ∧
    ∀ w, disk B z w → Inside (state B A) w := by
  induction tr with
  | nil =>
    have hdet : (realMat (initial (Fin m) B).A).det = ((2:ℝ)^height B)^m := by
      rw [start_matrix, det_smul, det_one, mul_one, upper, Nat.add_zero, Fintype.card_fin]
    have ht : 0 < steps m B := by have hm := NeZero.pos m; unfold steps periods; positivity
    refine ⟨ht, ?_, fun w hw => initial_inside hz hw⟩
    simp only [state, List.length_nil, hdet, potential, pow_zero, one_mul, le_refl]
  | @cons A a _ hv ih =>
    obtain ⟨ht,hd,hi⟩ := ih (fun a ha => hf a (List.mem_cons_of_mem _ ha))
    obtain ⟨hne,hw⟩ := hf a List.mem_cons_self
    rw [center, ite_eq_left ht.le] at hv
    obtain ⟨_,hdec,hstay⟩ := advance (-a) (bounds A ht.le) (by simpa using ht.le)
    rw [Fintype.card_fin] at hdec
    have hn : 0 ≤ 1 - (eta m : ℝ) / 32 := by
      have hm : 1 ≤ (m:ℝ) := by exact_mod_cast (NeZero.pos m)
      rw [eta_cast]
      have hη := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1024)
        (show (1024:ℝ) ≤ 1024 * m by linarith)
      linarith only [hη]
    have hd' : (realMat (state B (a :: A)).A).det ≤ potential m B (a :: A).length := by
      rw [List.length_cons, potential_succ]
      exact (hdec (neg_ne_zero.mpr hne)).trans (mul_le_mul_of_nonneg_left hd hn)
    have hi' : ∀ w, disk B z w → Inside (state B (a :: A)) w :=
      fun w h => hstay _ (hi w h) (cut hv (hw w h))
    exact ⟨shorter ht hd' hi', hd', hi'⟩

theorem feasible (k : ℕ) (small : SmallBall k) (F : Finset (QVector m))
    (he : ∀ a ∈ F, Encoded b a ∧ a ≠ 0)
    (hf : ∃ c : EdgeVec m, ∀ a ∈ F, 1 ≤ cost c (real a))
    (A : List (QVector m)) (tr : Transcript (center ((m + b + 2)^k)) A)
    (ha : ∀ a ∈ A, a ∈ F) : A.length < budget (k + 26) m b := by
  by_cases h : m = 0
  · subst m
    have hem : A = [] := by
      cases A with
      | nil => rfl
      | cons a A =>
        exact ((he a (ha a List.mem_cons_self)).2 (funext fun i => Fin.elim0 i)).elim
    rw [hem, List.length_nil, budget]
    positivity
  have : NeZero m := ⟨h⟩
  obtain ⟨z,hz,hw⟩ := small F he hf
  have hlen := (survive hz tr (fun a hin =>
    ⟨(he a (ha a hin)).2, fun w hw' => hw w hw' a (ha a hin)⟩)).1
  refine hlen.trans_le (le_trans ?_ (uniform_bound m b k))
  unfold stateBits precision
  omega

/-- Instantiate the rational ellipsoid algorithm with the radius bound for
the particular right-hand side of the marginal system. -/
def controller (k : ℕ) (small : SmallBall k) : ThinTrees.Marginal.Ellipsoid where
  exponent := k + 26
  ask {m} b := center ((m + b + 2)^k)
  query {m b} A _ _ i := by
    obtain ⟨p,q,hq,hp,hq',he⟩ := center_size (B := (m + b + 2)^k) A i
    have hu := Nat.pow_le_pow_right (by decide : 0 < 2) (uniform_bound m b k)
    exact ⟨p,q,hq,hp.trans hu,hq'.trans hu,he⟩
  feasible := feasible k small

end ThinTrees.Marginal.GLS
