module

public import ThinTrees.MoveQueries
public import PortedSDP.EllipsoidCover

@[expose] public section

/-! # Localization for integer submodular minimization

A nonoptimal prefix is at least one integer unit above an optimum.
Moving each coordinate of the optimum one radius towards the inside of
the cube leaves a ball on the strictly improving side of every such cut.
No lower bound on the volume of an optimal face is used. -/

noncomputable section
namespace ThinTrees.MoveSearch.SFM
open Finset Matrix SmoothedSDP.Ellipsoid

variable {m b : ℕ}

def scale (m b : ℕ) := m+b+4
def radius (m b : ℕ) := ((2:ℝ)^scale m b)⁻¹
def point (S : Subsets m) (i : Fin m) : ℝ := if i ∈ S then 1 else 0
def shifted (b : ℕ) (S : Subsets m) (i : Fin m) : ℝ :=
  if i ∈ S then 1 - radius m b else radius m b

def Near (b : ℕ) (S : Subsets m) (w : Fin m → ℝ) : Prop :=
  (w-shifted b S) ⬝ᵥ (w-shifted b S) ≤ (radius m b)^2

theorem radius_pos (m b : ℕ) : 0 < radius m b := by unfold radius; positivity

theorem radius_small (m b : ℕ) : radius m b ≤ 1/2 := by
  rw [radius,← one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    (le_self_pow₀ (by norm_num) (by unfold scale; omega))

theorem initial (S : Subsets m) (b : ℕ) :
    shifted b S ⬝ᵥ shifted b S ≤ ((2:ℝ)^scale m b)^2 := by
  have hr := radius_pos m b
  have hu := radius_small m b
  calc
    _ ≤ ∑ _ : Fin m, (1:ℝ) := by
      apply sum_le_sum
      intro i _
      have h : 0 ≤ shifted b S i ∧ shifted b S i ≤ 1 := by
        unfold shifted; split <;> constructor <;> linarith
      simpa using mul_le_mul h.2 h.2 h.1 zero_le_one
    _ = (m:ℝ) := by simp
    _ ≤ (2:ℝ)^m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
    _ ≤ ((2:ℝ)^scale m b)^2 := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by unfold scale; omega)

theorem Near.entry {S : Subsets m} {w : Fin m → ℝ} (h : Near b S w) (i : Fin m) :
    (0 ≤ w i ∧ w i ≤ 1) ∧ |w i - point S i| ≤ 2 * radius m b := by
  let v := w - shifted b S
  have ht : v i * v i ≤ v ⬝ᵥ v :=
    single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _) (mem_univ i)
  rw [← sq] at ht
  have hu := abs_le.mp ((sq_le_sq.mp (ht.trans h)).trans (le_of_eq (abs_of_pos (radius_pos m b))))
  simp only [v, Pi.sub_apply, shifted] at hu
  have hr := radius_small m b
  by_cases hi : i ∈ S <;> simp only [point,hi,ite_true,ite_false] at hu ⊢ <;>
    rw [abs_le] <;> constructor <;> constructor <;> linarith

theorem error_lt (m b : ℕ) :
    (m:ℝ) * (2 * 2^b * (2 * radius m b)) < 1 := by
  have hm : (m:ℝ) < 2^m := by exact_mod_cast (Nat.lt_two_pow_self (n := m))
  have h : (m:ℝ) * 4 * 2^b < (2:ℝ)^scale m b := by
    rw [scale,pow_add,pow_add]
    nlinarith only [mul_lt_mul_of_pos_right hm (by positivity : (0:ℝ) < 2^b),
      show (0:ℝ) < 2^m * 2^b by positivity]
  rw [radius]
  field_simp
  linarith only [h]

theorem Near.greedy {S : Subsets m} {w : Fin m → ℝ} (h : Near b S w)
    (x : Fin m → ℚ) (d : Fin m → ℤ) (hd : ∀ i, |d i| ≤ 2 * ((2^b:ℕ):ℤ))
    (gap : (1:ℚ) ≤ (∑ i, (d i:ℚ) * x i) - ∑ i ∈ S, (d i:ℚ)) :
    embed (fun i => (d i:ℚ)) ⬝ᵥ (w - embed x) < 0 := by
  have he : (∑ i, (d i:ℝ) * (w i - point S i)) < 1 := by
    calc
      _ ≤ ∑ _ : Fin m, (2:ℝ) * 2^b * (2 * radius m b) := by
        refine sum_le_sum fun i _ => (le_abs_self _).trans ?_
        rw [abs_mul]
        have hi : |(d i:ℝ)| ≤ 2 * 2^b := by exact_mod_cast hd i
        exact mul_le_mul hi (h.entry i).2 (abs_nonneg _) (by positivity)
      _ < 1 := by simpa using error_lt m b
  have hg : (1:ℝ) ≤ (∑ i, (d i:ℝ) * (x i:ℝ)) - ∑ i ∈ S, (d i:ℝ) := by
    exact_mod_cast gap
  have hp : (∑ i, (d i:ℝ) * point S i) = ∑ i ∈ S, (d i:ℝ) := by
    simp [point,mul_ite]
  simp only [mul_sub,sum_sub_distrib,hp] at he
  simp only [embed,dotProduct,Pi.sub_apply,Rat.cast_intCast,mul_sub,sum_sub_distrib]
  linarith

end ThinTrees.MoveSearch.SFM
