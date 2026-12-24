module

public import ThinTrees.OptTimeArithmetic
public import ThinTrees.MarginalOracle
public import OAI.Optimization.LinearProgramming.Compression.ProjectionSmallPoint

@[expose] public section

/-! The unit right-hand side allows us to double a small feasible point.
A ball about the result still satisfies every inequality. Its radius
and the initial search radius depend only on the dimension and row size.
This is only an existence argument. The controller never lists the rows. -/

namespace ThinTrees.Marginal
open Finset Matrix Optimization
open OAI.Optimization.LinearProgramming.Compression

variable {m b : ℕ}

theorem Encoded.entry {x : QVector m} (h : Encoded b x) (i : Fin m) : Bits b (x i) := by
  obtain ⟨p,q,hq,hp,hd,hx⟩ := h i
  exact Bits.of_fraction (q := q) (by positivity) hp (by simpa using hd) (by simpa using hx)

private def pointBits (m b : ℕ) := m*m + b*(m+2)*m

private theorem smallPoint (F : Finset (QVector m)) (he : ∀ a ∈ F, Encoded b a ∧ a ≠ 0)
    (hf : ∃ c : EdgeVec m, ∀ a ∈ F, 1 ≤ cost c (real a)) :
    ∃ c : EdgeVec m, (∀ i, |c i| ≤ (2:ℝ)^pointBits m b) ∧ ∀ a ∈ F, 1 ≤ cost c (real a) := by
  let A : Matrix ↥F (Fin m) ℚ := Matrix.of fun a i => -a.val i
  let r : ↥F → ℚ := fun _ => -1
  have hA (a : ↥F) (i) : Bits b (A a i) := ((he a a.property).1.entry i).neg
  have hr (a : ↥F) : Bits b (r a) :=
    (show Bits 0 (-1) by unfold Bits; decide).mono (Nat.zero_le b)
  have hne : ∃ c : EdgeVec m, (A.map (fun z : ℚ => (z : ℝ))) *ᵥ c ≤ fun a => (r a : ℝ) := by
    obtain ⟨c,hc⟩ := hf
    refine ⟨c,fun a => ?_⟩
    simpa [A,r,mulVec,dotProduct,cost,real,neg_mul,mul_comm] using hc a a.property
  obtain ⟨q,hq,hs⟩ := exists_small_rat_feasible A r (B := 2^b) Nat.one_le_two_pow hA hr hne
  have hsize : m.factorial * ((2^b)^(m+2))^m ≤ 2^pointBits m b := by
    rw [pointBits,pow_add 2 (m*m),pow_mul 2 m,pow_mul 2 (b*(m+2)),pow_mul 2 b]
    exact Nat.mul_le_mul_right _ ((Nat.factorial_le_pow _).trans
      (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))
  refine ⟨real q,?_,?_⟩
  · intro i
    have hi := hs i
    rw [Fintype.card_fin] at hi
    have h : Bits (pointBits m b) (q i) := ⟨hi.1.trans hsize,hi.2.trans hsize⟩
    unfold real
    exact_mod_cast h.abs_le
  intro a ha
  have hi := hq ⟨a,ha⟩
  have hh : 1 ≤ ∑ i, q i * a i := by
    simpa [A,r,mulVec,dotProduct,neg_mul,mul_comm] using hi
  unfold cost real
  exact_mod_cast hh

private theorem radius (m b : ℕ) :
    m + (pointBits m b + 1) * 2 ≤ (m+b+2)^8 ∧ m + b ≤ (m+b+2)^8 := by
  have h : (m+b+2)^3 ≤ (m+b+2)^8 := Nat.pow_le_pow_right (by omega) (by decide)
  unfold pointBits
  constructor <;> apply le_trans _ h <;> nlinarith [Nat.zero_le (m^3), Nat.zero_le (b^3),
    Nat.zero_le (m*b^2), Nat.zero_le (m^2*b), Nat.zero_le (m*b)]

theorem smallBall (F : Finset (QVector m)) (he : ∀ a ∈ F, Encoded b a ∧ a ≠ 0)
    (hf : ∃ c : EdgeVec m, ∀ a ∈ F, 1 ≤ cost c (real a)) :
    ∃ z : EdgeVec m, z ⬝ᵥ z ≤ ((2:ℝ)^((m+b+2)^8))^2 ∧
      ∀ w : EdgeVec m, (w-z) ⬝ᵥ (w-z) ≤ (((2:ℝ)^((m+b+2)^8))⁻¹)^2 →
        ∀ a ∈ F, 1 ≤ cost w (real a) := by
  obtain ⟨c,hc,hm⟩ := smallPoint F he hf
  let z : EdgeVec m := fun i => 2 * c i
  let N := (m+b+2)^8
  have hd : (m:ℝ) ≤ 2^m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
  refine ⟨z,?_,?_⟩
  · have hs (i : Fin m) : z i * z i ≤ ((2:ℝ)^(pointBits m b + 1))^2 := by
      rw [← sq,sq_le_sq,abs_of_pos (by positivity : 0 < (2:ℝ)^(pointBits m b + 1))]
      simp only [z,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),pow_succ']
      exact mul_le_mul_of_nonneg_left (hc i) (by norm_num)
    calc
      z ⬝ᵥ z ≤ ∑ _ : Fin m, ((2:ℝ)^(pointBits m b + 1))^2 :=
        sum_le_sum fun i _ => hs i
      _ = m * ((2:ℝ)^(pointBits m b + 1))^2 := by simp
      _ ≤ (2:ℝ)^m * ((2:ℝ)^(pointBits m b + 1))^2 := by gcongr
      _ ≤ ((2:ℝ)^N)^2 := by
        rw [← pow_mul,← pow_add,← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) ((radius m b).1.trans (by unfold N; omega))
  intro w hw a ha
  have hu (i : Fin m) : |(w-z) i| ≤ ((2:ℝ)^N)⁻¹ := by
    have hi : (w-z) i * (w-z) i ≤ (w-z) ⬝ᵥ (w-z) :=
      single_le_sum (f := fun j => (w-z) j * (w-z) j) (fun j _ => mul_self_nonneg _) (mem_univ i)
    rw [← sq] at hi
    exact (sq_le_sq.mp (hi.trans hw)).trans (le_of_eq (abs_of_pos (by positivity)))
  have herr : |cost (w-z) (real a)| ≤ 1 := by
    calc
      _ ≤ ∑ i, |(w-z) i * real a i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin m, ((2:ℝ)^N)⁻¹ * 2^b := by
        apply sum_le_sum
        intro i _
        rw [abs_mul]
        have hi : |real a i| ≤ (2:ℝ)^b := by
          unfold real
          exact_mod_cast ((he a ha).1.entry i).abs_le
        exact mul_le_mul (hu i) hi (abs_nonneg _) (by positivity)
      _ = (m:ℝ) * 2^b / 2^N := by simp [div_eq_mul_inv]; ring
      _ ≤ 1 := by
        rw [div_le_iff₀ (by positivity),one_mul]
        refine (mul_le_mul_of_nonneg_right hd (by positivity : (0:ℝ) ≤ 2^b)).trans ?_
        rw [← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (radius m b).2
  have hid : cost (w-z) (real a) = cost w (real a) - 2 * cost c (real a) := by
    simp only [cost,Pi.sub_apply,z,sub_mul,sum_sub_distrib,mul_sum,mul_assoc]
  linarith only [hid, (abs_le.mp herr).1, hm a ha]

end ThinTrees.Marginal
