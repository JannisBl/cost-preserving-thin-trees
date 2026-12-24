module

public import ThinTrees.OptBisection

@[expose] public section

/-! # Query size in the rational bisection of Lemma 3.6

Use the product of the input denominators. The shifts need four more
bits and each midpoint needs one more, regardless of the answers.
-/

namespace ThinTrees.Optimization
variable {M ν : ℚ}

def precisionBits (M ν : ℚ) := M.num.natAbs.size + ν.den.size

private theorem denominator_bound (M : ℚ) (ν : ℚ) :
    (M.den * ν.den : ℚ) * M ≤ 2 ^ precisionBits M ν := by
  have he : (M.den : ℚ) * M = M.num := M.den_mul_eq_num
  have ha : (M.num : ℚ) ≤ 2 ^ M.num.natAbs.size := by
    have h : M.num ≤ (M.num.natAbs : ℤ) := by omega
    exact_mod_cast h.trans (Int.ofNat_le.mpr (Nat.lt_size_self _).le)
  have hb : (ν.den : ℚ) ≤ 2 ^ ν.den.size := by exact_mod_cast (Nat.lt_size_self _).le
  rw [mul_right_comm, he, precisionBits, pow_add]
  exact mul_le_mul ha hb (by positivity) (by positivity)

theorem rounds_bound (hm : 1 ≤ M) (hv : 0 < ν) :
    rounds M ν ≤ 3 * (precisionBits M ν + 2) := by
  have hn : (1:ℚ) ≤ (M.den * ν.den : ℚ) * ν := by
    rw [mul_assoc, Rat.den_mul_eq_num]
    have hp : (0:ℚ) < ν.num := by rw [← Rat.den_mul_eq_num]; exact mul_pos (by exact_mod_cast ν.den_pos) hv
    have hν : 1 ≤ ν.num := by exact_mod_cast (show 0 < ν.num by exact_mod_cast hp)
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast M.den_pos) (by exact_mod_cast hν)
  have hc : ⌈2*M/ν⌉₊ ≤ 2 ^ (precisionBits M ν + 1) := by
    apply Nat.ceil_le.mpr
    push_cast
    rw [div_le_iff₀ hv, pow_succ]
    calc
      2*M ≤ 2*M*((M.den * ν.den : ℚ) * ν) := le_mul_of_one_le_right (by linarith) hn
      _ = ((M.den * ν.den : ℚ) * M) * 2 * ν := by ring
      _ ≤ 2 ^ precisionBits M ν * 2 * ν := by gcongr; exact denominator_bound M ν
  have hh := Nat.log_mono_right (b := 2) hc
  rw [Nat.log_pow (by decide : 1 < 2)] at hh
  rw [rounds,Nat.log2_eq_log_two]
  omega

private def scale (M ν : ℚ) (k : ℕ) := (M.den * ν.den : ℚ) * 2^(k+4)

private def endpoint (M ν : ℚ) (k : ℕ) (x : ℚ) : Prop :=
  -M ≤ x ∧ x ≤ M ∧ ∃ z : ℤ, scale M ν k * x = z

private theorem next_scale (M ν : ℚ) (k : ℕ) : scale M ν (k+1) = 2 * scale M ν k := by
  unfold scale
  rw [show k+1+4 = k+4+1 by omega, pow_succ]
  ring

private theorem endpoint.next {k : ℕ} {x : ℚ} (h : endpoint M ν k x) : endpoint M ν (k+1) x := by
  obtain ⟨h₁,h₂,z,hz⟩ := h
  exact ⟨h₁,h₂,2*z,by rw [next_scale,mul_assoc,hz]; push_cast; rfl⟩

private theorem interval (hm : 1 ≤ M) (hv : 0 < ν) (test : ℚ → Bool) (k : ℕ) :
    let I := (step test ν)^[k] (-M,M)
    endpoint M ν k I.1 ∧ endpoint M ν k I.2 := by
  induction k with
  | zero =>
    have h : scale M ν 0 * M = ((M.num * ν.den * 16 : ℤ) : ℚ) := by
      unfold scale
      push_cast
      rw [← Rat.den_mul_eq_num]
      ring
    exact ⟨⟨by simp,by simpa using (show -M ≤ M by linarith),-(M.num * ν.den * 16),
      by simp [h]⟩,⟨by simpa using (show -M ≤ M by linarith),by simp,_,h⟩⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    let I := (step test ν)^[k] (-M,M)
    change endpoint M ν (k+1) (step test ν I).1 ∧ endpoint M ν (k+1) (step test ν I).2
    have hh : endpoint M ν k I.1 ∧ endpoint M ν k I.2 := ih
    obtain ⟨ha,hb⟩ := hh
    have ha' := ha.next
    have hb' := hb.next
    obtain ⟨ha₁,ha₂,a,ea⟩ := ha
    obtain ⟨hb₁,hb₂,b,eb⟩ := hb
    let t : ℤ := M.den * ν.num * 2^k
    have et : scale M ν k * ν = 16 * (t:ℚ) := by
      unfold t scale
      push_cast
      rw [← Rat.den_mul_eq_num,pow_add]
      ring
    unfold step
    split
    · exact ⟨ha',hb'⟩
    dsimp only
    split
    · refine ⟨⟨by linarith,by linarith,a+b-2*t,?_⟩,hb'⟩
      rw [next_scale]
      push_cast
      linarith only [ea,eb,et]
    · refine ⟨ha',⟨by linarith,by linarith,a+b+4*t,?_⟩⟩
      rw [next_scale]
      push_cast
      linarith only [ea,eb,et]

/-- At each prefix, including the last one used to return the answer,
the numerator and denominator admit a common linear bit bound. -/
theorem query_bits (hm : 1 ≤ M) (hv : 0 < ν) (test : ℚ → Bool)
    (k : ℕ) (hk : k ≤ rounds M ν) :
    let I := (step test ν)^[k] (-M,M)
    let bits := 4 * precisionBits M ν + 11
    ∃ (p : ℤ) (q : ℕ), 0 < q ∧ p.natAbs ≤ 2^bits ∧ q ≤ 2^bits ∧
      (I.1 + I.2)/2 = (p:ℚ)/q := by
  intro I bits
  obtain ⟨⟨hl,hu,a,ha⟩,⟨hl',hu',b,hb⟩⟩ := interval hm hv test k
  let q := M.den * ν.den * 2^(k+5)
  have hq : 0 < q := Nat.mul_pos (Nat.mul_pos M.den_pos ν.den_pos) (by positivity)
  have hq' : (q:ℚ) = 2 * scale M ν k := by
    rw [← next_scale]
    simp [q,scale,Nat.add_assoc]
  have hbound : (q:ℚ)*M ≤ 2^bits := by
    rw [hq',scale]
    calc
      _ = ((M.den * ν.den : ℚ)*M) * 2^(k+5) := by rw [show k+5 = k+4+1 by omega,pow_succ]; ring
      _ ≤ (2 : ℚ)^precisionBits M ν * 2^(k+5) := by gcongr; exact denominator_bound M ν
      _ ≤ 2^bits := by
        rw [← pow_add]
        apply pow_le_pow_right₀ (by norm_num)
        have := rounds_bound hm hv
        unfold bits
        omega
  have he : (q:ℚ) * ((I.1 + I.2)/2) = ((a+b : ℤ) : ℚ) := by
    rw [hq', Int.cast_add, ← ha, ← hb]
    unfold I
    ring
  refine ⟨a+b,q,hq,?_,?_,(eq_div_iff (by positivity : (q:ℚ) ≠ 0)).mpr (by rw [mul_comm]; exact he)⟩
  · have hh : |((a+b : ℤ) : ℚ)| ≤ (2:ℚ)^bits := by
      rw [← he,abs_mul,abs_of_pos (by positivity : 0 < (q:ℚ))]
      apply le_trans _ hbound
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold I
      rw [abs_le]
      constructor <;> linarith
    rw [← Int.cast_abs] at hh
    have h : |a+b| ≤ (2:ℤ)^bits := by exact_mod_cast hh
    rw [← Int.natCast_natAbs] at h
    exact_mod_cast h
  · exact_mod_cast (le_mul_of_one_le_right (by positivity : 0 ≤ (q:ℚ)) hm).trans hbound

end ThinTrees.Optimization
