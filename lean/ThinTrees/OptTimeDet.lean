module

public import ThinTrees.OptTimeArithmetic
public import ThinTrees.IntegerOracle
public import ThinTrees.MinorBits

@[expose] public section

/-! # Input and output sizes of the determinant queries in Lemma 3.6

Clear all entry denominators at once. Every minor of the resulting
matrix has a common bit bound, including minors used in exact elimination.
-/

namespace ThinTrees.Optimization
open Finset Matrix

def detBits (d b : ℕ) := d^2 + (b*(d*d)+b)*d

theorem detBits_mono {d n b c : ℕ} (hd : d ≤ n) (hb : b ≤ c) :
    detBits d b ≤ detBits n c := by unfold detBits; gcongr

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {b : ℕ}

theorem det_bits {A : Matrix ι ι ℚ} (ha : ∀ i j, Bits b (A i j)) :
    Bits (detBits (Fintype.card ι) b) A.det := by
  let d := Fintype.card ι
  let D := ∏ ij : ι × ι, (A ij.1 ij.2).den
  let X := A.map (fun a => (a:ℝ))
  have hD : 0 < D := prod_pos fun _ _ => Rat.den_pos _
  have hD' : D ≤ 2^(b*(d*d)) := by
    refine (prod_le_prod (s := univ) (f := fun ij : ι × ι => (A ij.1 ij.2).den)
      (g := fun _ => 2^b) (fun ij _ => (ha _ _).2)).trans ?_
    simp [d,pow_mul]
  have hg : Form.OnGrid D X := by
    intro i j
    have hc : Form.Clears (A i j).den (X i j) := by
      refine ⟨(A i j).num, ?_⟩
      change ((A i j).den:ℝ) * ((A i j:ℚ):ℝ) = (A i j).num
      exact_mod_cast Rat.den_mul_eq_num (A i j)
    exact hc.enlarge (dvd_prod_of_mem (fun ij : ι × ι => (A ij.1 ij.2).den)
      (mem_univ (i,j)))
  have hv (i j) : |(D:ℝ)*X i j| ≤ 2^(b*(d*d)+b) := by
    rw [abs_mul,abs_of_pos (show 0 < (D:ℝ) by positivity),pow_add]
    apply mul_le_mul _ _ (abs_nonneg _) (by positivity)
    · exact_mod_cast hD'
    · change |((A i j:ℚ):ℝ)| ≤ 2^b
      exact_mod_cast (ha i j).abs_le
  obtain ⟨z,hz,hz'⟩ := hg.det_bound hv
  refine Bits.of_fraction (p := z) (q := ((D^d : ℕ):ℤ)) (by positivity) hz' ?_ ?_
  · rw [Int.natAbs_natCast]
    apply (Nat.pow_le_pow_left hD' d).trans
    rw [← pow_mul]
    unfold detBits d
    gcongr
    exact (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans (Nat.le_add_left _ _)
  · apply (eq_div_iff (by positivity : (((D^d:ℕ):ℤ):ℚ) ≠ 0)).mpr
    rw [mul_comm]
    apply Rat.cast_injective (α := ℝ)
    push_cast
    exact hz

variable {E : Type*} [DecidableEq E] [Fintype E]

def principalBits (m b : ℕ) := detBits (m*2) (b+1)

theorem principal_bits {K : Matrix (E × Bool) (E × Bool) ℚ}
    (hk : ∀ i j, Bits b (K i j)) (F : Finset E) :
    Bits (principalBits (Fintype.card E) b) (principal K F) := by
  let S := F ×ˢ (univ : Finset Bool)
  have hcard : Fintype.card ↥S ≤ Fintype.card E * 2 := by
    rw [Fintype.card_coe]; simpa only [Fintype.card_prod,Fintype.card_bool] using (Finset.card_le_univ S)
  have hb (i j) : Bits (b+1) ((1 + K) i j) := by
    rw [Matrix.add_apply, Matrix.one_apply]
    have hi : Bits 0 (if i = j then 1 else 0) := by split <;> unfold Bits <;> decide
    simpa using hi.add (hk i j)
  exact (det_bits (A := (1+K).submatrix (fun i : ↥S => i.val) (fun i : ↥S => i.val))
    (fun _ _ => hb _ _)).mono (detBits_mono hcard le_rfl)

end ThinTrees.Optimization
