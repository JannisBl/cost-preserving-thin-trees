module

public import ThinTrees.PrizeOracle
public import ThinTrees.OptTimeArithmetic
public import ThinTrees.GridSize
public import ThinTrees.TimePoly

@[expose] public section
/-! # Uniform bounds at every guess and every dyadic level of Section 3.5 -/

namespace ThinTrees.PrizeAlgorithm
open Time Optimization Marginal Finset
variable {m b i : ℕ} {η : ℚ}

theorem coord_bits (p : QVector m) (i : Fin m) : Bits (Marginal.bits p) (p i) := by
  have h : max (p i).num.natAbs.size (p i).den.size ≤ Marginal.bits p :=
    le_sup (f := fun i => max (p i).num.natAbs.size (p i).den.size) (mem_univ i)
  exact ⟨(Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (by omega)),
    (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩

def inputSize (n : ℕ) (x d p : QVector m) (η : ℚ) :=
  n + m + Marginal.bits x + Marginal.bits d + Marginal.bits p + η.num.natAbs.size + η.den.size + ⌈η⁻¹⌉₊ + 1

structure Size (m : ℕ) (η : ℚ) (b : ℕ) : Prop where
  edges : m ≤ b
  digits : Bits b η
  reciprocal : ⌈η⁻¹⌉₊ ≤ b
  pos : 0 < η
  small : η < 1

theorem input_size (n : ℕ) (x d p : QVector m) (he : (0:ℝ) < η) (hu : (η:ℝ) < 1) :
    Size m η (inputSize n x d p η) := by
  unfold inputSize
  refine ⟨by omega,⟨?_,?_⟩,by omega,by exact_mod_cast he,by exact_mod_cast hu⟩ <;>
    exact (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (by omega))

def countLimit (b : ℕ) := 8*b*b+1

def precisionLimit (b : ℕ) := 16*(countLimit b)^2*b + (b+16+2*(countLimit b)) + 1

theorem count_poly : Time.Poly countLimit :=
  (((Time.Poly.const 8).mul Time.Poly.id).mul Time.Poly.id).add (.const 1)

theorem precision_poly : Time.Poly precisionLimit :=
  ((((Time.Poly.const 16).mul (count_poly.pow 2)).mul Time.Poly.id).add
    ((Time.Poly.id.add (.const 16)).add ((Time.Poly.const 2).mul count_poly))).add (.const 1)

theorem guesses (m : ℕ) : Nat.clog 2 m ≤ m :=
  Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le

theorem guess_le (hi : i ≤ Nat.clog 2 m) : 2^i ≤ 2*m+1 := by
  cases i with
  | zero => simp
  | succ i =>
    have h : 2^i < m := Nat.pow_lt_of_lt_clog hi
    rw [pow_succ]
    omega

namespace Size

theorem counts (s : Size m η b) : 2^(height η m) ≤ countLimit b := by
  by_cases hm : 0 < m
  · have hh := height_lt (η := η) (by exact_mod_cast s.pos) (by exact_mod_cast s.small) hm
    have h : (2:ℚ)^height η m < 8*m/η := by
      rw [lt_div_iff₀ s.pos, mul_comm]; exact_mod_cast hh
    have hu : (2:ℚ)^height η m ≤ 8*b*b := by
      apply h.le.trans
      rw [div_eq_mul_inv]
      exact mul_le_mul (by gcongr; exact s.edges) (Nat.ceil_le.mp s.reciprocal)
        (inv_nonneg.mpr s.pos.le) (by positivity)
    exact (show 2^height η m ≤ 8*b*b by exact_mod_cast hu).trans (Nat.le_succ _)
  simp [show m = 0 by omega, height,countLimit]

theorem levels (s : Size m η b) : height η m ≤ countLimit b :=
  Nat.lt_two_pow_self.le.trans s.counts

theorem accuracy_bounds (s : Size m η b) (hi : i < height η m) :
    Bits (precisionLimit b) (accuracy η i) ∧
    ⌈(accuracy η i)⁻¹⌉₊ ≤ precisionLimit b := by
  have hh : i+1 ≤ countLimit b := hi.trans_le s.levels
  have hl := (parameters η (by exact_mod_cast s.pos) (by exact_mod_cast s.small) hi).2
  constructor
  · have h : Bits (countLimit b) ((i:ℚ)+1) := by simpa using (Bits.natural (i+1)).mono hh
    have h16 : Bits 16 16 := by simpa using Bits.natural 16
    rw [accuracy,sq]
    exact (s.digits.div (h16.mul (h.mul h))).mono (c := precisionLimit b) (by unfold precisionLimit; omega)
  rw [hl,div_eq_mul_inv]
  refine le_trans (b := 16 * countLimit b ^ 2 * b) ?_ (by unfold precisionLimit; omega)
  apply Nat.ceil_le.mpr
  push_cast
  apply mul_le_mul _ (Nat.ceil_le.mp s.reciprocal) (inv_nonneg.mpr s.pos.le) (by positivity)
  gcongr
  exact_mod_cast hh

end Size

/-- IFF query count as a function of the ground set and the bit size
of the oracle values. The entry k labels a rank test at denominator 2k. -/
def RankQueries (o : Oracles m) (p : ℕ → ℕ) : Prop :=
  ∀ k, o.queries k ≤ p (m + (2*k*m).size + 1)

def rankInput (b : ℕ) := b + 2*countLimit b*b + 1
def queryLimit (p : ℕ → ℕ) (b : ℕ) :=
  (b+1) * (countLimit b * (2*b^3*(p (rankInput b)+1)*b)) + b

theorem rank_poly : Time.Poly rankInput :=
  (Time.Poly.id.add (((Time.Poly.const 2).mul count_poly).mul .id)).add (.const 1)

theorem query_poly {p : ℕ → ℕ} (hp : Time.Poly p) : Time.Poly (queryLimit p) :=
  ((Time.Poly.id.add (.const 1)).mul (count_poly.mul ((((Time.Poly.const 2).mul
    (Time.Poly.id.pow 3)).mul ((hp.comp rank_poly).add (.const 1))).mul .id))).add .id

theorem query_bound (s : Size m η b) {p : ℕ → ℕ} (hp : Time.Poly p) {o : Oracles m}
    (ho : RankQueries o p) : calls o η ≤ queryLimit p b := by
  have hm := s.edges
  refine (calls_le o η (p (rankInput b)) ?_).trans ?_
  · intro j hj
    have h : 2^j ≤ countLimit b :=
      (Nat.pow_le_pow_right (by decide) hj.le).trans s.counts
    apply (ho _).trans
    apply hp.mono
    unfold rankInput
    have hs : (2*2^j*m).size ≤ 2*2^j*m := Nat.size_le.mpr Nat.lt_two_pow_self
    exact Nat.add_le_add_right (Nat.add_le_add hm (hs.trans (by gcongr))) _
  · unfold queryLimit
    have := (guesses m).trans hm
    have := s.levels
    gcongr

end ThinTrees.PrizeAlgorithm
