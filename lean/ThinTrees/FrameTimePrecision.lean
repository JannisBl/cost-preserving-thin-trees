module

public import ThinTrees.FrameTimeLoop

@[expose] public section

/-! # Exact radical descriptions and fixed precision output

A bracket endpoint after j steps is a multiple of 2⁻ʲ in [0,2],
independently of the rational being compared. Thus a comparison needs
only the bits of the fixed squared coordinate and O(j) further bits.
-/

noncomputable section
namespace ThinTrees.Frame
open Matrix Finset Elimination

def Dyadic (j : ℕ) (x : ℚ) := 0 ≤ x ∧ x ≤ 2 ∧ ∃ z : ℤ, (2:ℚ)^j*x = z

variable {j k : ℕ} {x y : ℚ}

lemma Dyadic.next (hx : Dyadic j x) : Dyadic (j+1) x := by
  obtain ⟨hl,hu,a,ha⟩ := hx
  exact ⟨hl,hu,2*a,by rw [pow_succ',mul_assoc,ha]; push_cast; rfl⟩

lemma Dyadic.midpoint (hx : Dyadic j x) (hy : Dyadic j y) : Dyadic (j+1) ((x+y)/2) := by
  obtain ⟨hl,hu,a,ha⟩ := hx
  obtain ⟨hl',hu',b,hb⟩ := hy
  refine ⟨by linarith,by linarith,a+b,?_⟩
  rw [pow_succ]
  push_cast
  rw [← ha,← hb]
  ring

lemma Dyadic.size (hx : Dyadic j x) : Sized (j+1) x := by
  obtain ⟨hl,hu,z,hz⟩ := hx
  have hn : 0 ≤ (z:ℚ) := hz ▸ (by positivity : 0 ≤ (2:ℚ)^j*x)
  have hb : (z:ℚ) ≤ 2^(j+1) := by
    rw [← hz,pow_succ]
    exact mul_le_mul_of_nonneg_left hu (by positivity)
  refine ⟨z,2^j,by positivity,?_,?_,?_⟩
  · have hn' : 0 ≤ z := by exact_mod_cast hn
    rw [← Nat.cast_le (α := ℤ),Int.natCast_natAbs,abs_of_nonneg hn']
    exact_mod_cast hb
  · rw [Int.natAbs_pow]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_succ j)
  · rw [eq_div_iff (by positivity),mul_comm]
    push_cast
    exact hz

theorem bracket_bits (q : ℚ) (j : ℕ) :
    Dyadic j (bracket q j).1 ∧ Dyadic j (bracket q j).2 := by
  induction j with
  | zero => exact ⟨⟨by norm_num [bracket],by norm_num [bracket],0,by simp [bracket]⟩,
      by norm_num [bracket],by norm_num [bracket],2,by norm_num [bracket]⟩
  | succ j ih =>
    simp only [bracket]
    split
    · exact ⟨ih.1.midpoint ih.2,ih.2.next⟩
    exact ⟨ih.1.next,ih.1.midpoint ih.2⟩

theorem coordinate_bits (a r : ℚ) (bits : ℕ) : Sized (bits+2) (coordinate a r bits) := by
  have h := (bracket_bits (a^2*r) (bits+1)).1.size
  unfold coordinate
  split
  · exact h.neg
  exact h

theorem comparison_bits (q : ℚ) (j : ℕ) :
    let p := bracket q j
    Sized (2*(j+2)) (((p.1+p.2)/2)^2) := by
  obtain ⟨hl,hu⟩ := bracket_bits q j
  have h := (hl.midpoint hu).size
  simp only [sq,two_mul]
  exact h.mul h

/-- A coordinate represented by a signed rational factor and a
nonnegative rational radicand. -/
structure Expr where
  a : ℚ
  r : ℚ
  nn : 0 ≤ (r:ℝ)

namespace Expr

def value (e : Expr) : ℝ := e.a * Real.sqrt e.r
def evaluate (e : Expr) (bits : ℕ) : ℚ := coordinate e.a e.r bits
def small (e : Expr) (k : ℕ) := Sized k e.a ∧ Sized k e.r
def scale (e : Expr) : Expr := ⟨e.a,e.r/2,by push_cast; exact div_nonneg e.nn (by norm_num)⟩
def zero : Expr := ⟨0,0,by simp⟩

theorem scale_value (e : Expr) : e.scale.value = (Real.sqrt 2)⁻¹ * e.value := by
  simp only [scale,value,Rat.cast_div,Rat.cast_ofNat,Real.sqrt_div e.nn]
  ring

theorem scale_small {e : Expr} (h : e.small k) : e.scale.small (k+2) :=
  ⟨h.1.mono (by omega),h.2.div (by simpa using Sized.nat 2)⟩

theorem zero_small (k : ℕ) : zero.small k := ⟨Sized.zero _,Sized.zero _⟩

theorem query_size {e : Expr} (h : e.small k) : Sized (3*k) (e.a^2*e.r) := by
  rw [show 3*k = k+k+k by omega,sq]
  exact (h.1.mul h.1).mul h.2

theorem evaluate_error (e : Expr) (hu : e.value^2 ≤ 4) (bits : ℕ) :
    |(e.evaluate bits:ℝ) - e.value| ≤ (1/2:ℝ)^bits :=
  coordinate_error e.nn hu bits

end Expr

variable {n m b : ℕ} {G : Graph (n+1) m}

def representationBits (n m b : ℕ) :=
  let k := dataBits n m b
  coeffBits n k + weightBits m b + pivotBits n k

theorem weights_pos (h : Packed G b) (hb : 1 ≤ b) :
    (castM (rationalS G (weights G b))).PosDef := by
  rw [cast_S]
  exact positive h hb (weights_spec h hb).1

def expression (h : Packed G b) (hb : 1 ≤ b) (e : Fin m) (i : Fin n) : Expr :=
  let q := weights G b
  ⟨coeff G q e i,q e / pivot (rationalS G q) i,by
    have hp := pivot_pos _ (pos _ (weights_pos h hb)) i
    rw [Rat.cast_div]
    exact div_nonneg ((weights_spec h hb).1 e).le (by exact_mod_cast hp.le)⟩

theorem expression_bits (h : Packed G b) (hb : 1 ≤ b) (e : Fin m) (i : Fin n) :
    (expression h hb e i).small (representationBits n m b) := by
  obtain ⟨_,_,hq,hA⟩ := frame_cost G b
  have hp := weights_pos h hb
  refine ⟨(dot_size hp hA G e i).mono ?_,((hq e).div (pivot_size hp hA i)).mono ?_⟩ <;>
    simp only [representationBits] <;> omega

theorem expression_value (h : Packed G b) (hb : 1 ≤ b) (e : Fin m) (i : Fin n) :
    (expression h hb e i).value =
      vectors G (lift (weights G b)) (whitening (rationalS G (weights G b))) e i :=
  (coord_eq _ (pos _ (weights_pos h hb)) e i).symm

theorem expression_frame (h : Packed G b) (hb : 1 ≤ b) :
    let u := fun e i => (expression h hb e i).value
    (∑ e, vecMulVec (u e) (u e) = 1) ∧
      (∀ e, u e ⬝ᵥ u e ≤ threshold b) ∧ InternalRank G u := by
  obtain ⟨hw,hs,_⟩ := weights_spec h hb
  obtain ⟨hW,hW'⟩ := whitening_eq (pos _ (weights_pos h hb))
  rw [cast_S] at hW hW'
  simp only [expression_value]
  exact ⟨frame_matrix hw hW,fun e => (vector_length hw hW' e).le.trans (hs e),
    partition_rank G _ _⟩

set_option maxHeartbeats 500000 in
theorem computer_frame (h : Packed G b) (hb : 1 ≤ b) :
    let u := fun e i => (expression h hb e i).value
    (∑ e, vecMulVec (u e) (u e) = 1) ∧
      (∀ e, u e ⬝ᵥ u e ≤ threshold b) ∧ InternalRank G u ∧
    ∀ bits e i, Sized (bits+2) (approx G b bits e i) ∧
      Sized (3 * representationBits n m b) ((expression h hb e i).a^2*(expression h hb e i).r) ∧
      |(approx G b bits e i:ℝ) - u e i| ≤ (1/2:ℝ)^bits := by
  obtain ⟨hm,hl,hr⟩ := expression_frame h hb
  refine ⟨hm,hl,hr,fun bits e i => ⟨coordinate_bits (expression h hb e i).a (expression h hb e i).r bits,Expr.query_size
    (expression_bits h hb e i),Expr.evaluate_error (expression h hb e i) ?_ bits⟩⟩
  have hi : (expression h hb e i).value^2 ≤
      ∑ j, (expression h hb e j).value * (expression h hb e j).value := by
    rw [sq]
    exact single_le_sum (f := fun j => (expression h hb e j).value *
      (expression h hb e j).value) (fun _ _ => mul_self_nonneg _) (mem_univ i)
  refine (hi.trans (hl e)).trans ?_
  have hb' : 1 ≤ (b:ℝ) := by exact_mod_cast hb
  unfold threshold
  have ht := div_le_self (show (0:ℝ) ≤ 1 + 1/b by positivity) hb'
  linarith only [ht,div_le_self (show (0:ℝ) ≤ 1 by norm_num) hb']

end ThinTrees.Frame
