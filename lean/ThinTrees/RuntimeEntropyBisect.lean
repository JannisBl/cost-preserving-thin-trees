module

public import ThinTrees.RuntimeEntropyExecute
public import ThinTrees.OptQueryBits

@[expose] public section

/-! # Guarded bisection of the midpoint objective

The midpoint bit bound applies to every answer sequence. At every
prefix an endpoint is either initial, inherited, or obtained by a
single rational shift from one such midpoint. Thus the entire state,
including the two framed rational encodings, is polynomially bounded.
-/

namespace ThinTrees.RuntimeThreshold
open Turing.MultiTapeTM ComputableInPolyTime
open Optimization (Bits rounds precisionBits step bisect)
open Midpoint Midpoint.Program

abbrev encInterval := encProd encRat encRat

def bound (m v : ℚ) :=
  Threshold.width m + (4 * precisionBits m v + 11) + Threshold.width v + 5

theorem interval_bits {m v : ℚ} (hm : 1 ≤ m) (hv : 0 < v)
    (f : ℚ → Bool) (k : ℕ) (hk : k ≤ rounds m v) :
    let I := (step f v)^[k] (-m,m)
    Bits (bound m v) I.1 ∧ Bits (bound m v) I.2 := by
  induction k with
  | zero =>
    have h := (Threshold.width_bits m).mono (show Threshold.width m ≤ bound m v by
      unfold bound; omega)
    exact ⟨h.neg,h⟩
  | succ k ih =>
    have hl := (Nat.le_succ k).trans hk
    let I := (step f v)^[k] (-m,m)
    obtain ⟨p,q,hq,hp,hq',he⟩ := Optimization.query_bits hm hv f k hl
    have hb : Bits (4 * precisionBits m v + 11) ((I.1+I.2)/2) :=
      Bits.of_fraction (q := (q:ℤ)) (by omega) hp (by simpa using hq') (by simpa using he)
    have h := Threshold.width_bits v
    have h₁ := (hb.sub (h.div (show Bits 4 16 by unfold Bits; decide))).mono
      (show 4*precisionBits m v + 11 + (Threshold.width v + 4) + 1 ≤ bound m v by
        unfold bound; omega)
    have h₂ := (hb.add (h.div (show Bits 4 8 by unfold Bits; decide))).mono
      (show 4*precisionBits m v + 11 + (Threshold.width v + 4) + 1 ≤ bound m v by
        unfold bound; omega)
    rw [Function.iterate_succ_apply']
    simp only [Optimization.step]
    split
    · exact ih hl
    split
    · exact ⟨h₁,(ih hl).2⟩
    · exact ⟨(ih hl).1,h₂⟩

theorem encoded_bits {q : ℚ} {n : ℕ} (h : Bits n q) :
    (encRat q).length ≤ 3*n + 6 := by
  have hp : (2:ℕ)^n < 2^(n+1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  have := Nat.size_le.mpr (h.1.trans_lt hp)
  have := Nat.size_le.mpr (h.2.trans_lt hp)
  rw [length_encRat]
  omega

theorem interval_length {m v : ℚ} (hm : 1 ≤ m) (hv : 0 < v) (f : ℚ → Bool)
    (k : ℕ) (hk : k ≤ rounds m v) :
    (encInterval ((step f v)^[k] (-m,m))).length ≤ 9*bound m v + 19 := by
  obtain ⟨ha,hb⟩ := interval_bits hm hv f k hk
  rw [encInterval,length_encProd]
  have := encoded_bits ha
  have := encoded_bits hb
  omega

section Machine
variable {X : Type} {enc : X ↪ List Bool} {m v : X → ℚ} {f : X → ℚ → Bool}
    (hm : ComputableInPolyTime m enc encRat) (hv : ComputableInPolyTime v enc encRat)
    (ht : ComputableInPolyTime (fun p : X × ℚ => f p.1 p.2) (encProd enc encRat) encBool)

theorem ceil_time : ComputableInPolyTime (fun q : ℚ => ⌈q⌉₊) encRat encNat := by
  refine (intBin_toNat.comp (intBin_neg.comp (rat_floor.comp rat_neg))).of_enc_eq fun q => ?_
  change encNat (-⌊-q⌋).toNat = encNat ⌈q⌉₊
  rw [Int.floor_neg,neg_neg,Int.ceil_toNat]

include hm hv in
theorem rounds_time (h₁ : ∀ i, 1 ≤ m i) (h₂ : ∀ i, 0 < v i) :
    ComputableInPolyTime (fun i => rounds (m i) (v i)) enc encUnary := by
  have hc := ceil_time.comp (rat_div' (rat_mul' (const 2) hm) hv)
  refine (unary_mul' (const 3) (binary_size.comp hc)).of_enc_eq fun i => ?_
  have hp : 0 < ⌈2*m i/v i⌉₊ := Nat.ceil_pos.mpr
    (div_pos (mul_pos (by norm_num) (lt_of_lt_of_le (by norm_num) (h₁ i))) (h₂ i))
  simp only [Function.comp_def,Nat.size_eq_log_two_add_one hp.ne',rounds,Nat.log2_eq_log_two]

include hv ht in
theorem step_time :
    ComputableInPolyTime (fun p : X × ℚ × ℚ => step (f p.1) (v p.1) p.2)
      (encProd enc encInterval) encInterval := by
  have hp := fst enc encInterval
  have hI := snd enc encInterval
  have hw := hv.comp hp
  have hz := rat_div' (rat_add' hI.fst' hI.snd') (const 2)
  have hh := ht.comp (hp.prod hz)
  exact ite_decide (rat_le' (rat_sub' hI.snd' hI.fst') hw) hI
    (hh.ite ((rat_sub' hz (rat_div' hw (const 16))).prod hI.snd')
      (hI.fst'.prod (rat_add' hz (rat_div' hw (const 8)))))

include hm hv ht in
theorem bisect_time (h₁ : ∀ i, 1 ≤ m i) (h₂ : ∀ i, 0 < v i) :
    ComputableInPolyTime (fun i => bisect (f i) (m i) (v i)) enc encRat := by
  have hp := unary_add' (binary_size.comp (intBin_natAbs.comp (rat_num.comp hm)))
    (binary_size.comp (rat_den.comp hv))
  have hb := unary_add' (unary_add' (unary_add' (width_time.comp hm)
    (unary_add' (unary_mul' (const 4) hp) (const 11))) (width_time.comp hv)) (const 5)
  have hs := unary_add' (unary_mul' (const 9) hb) (const 19)
  have hr := iterateWith (step := fun i => step (f i) (v i)) id' (rounds_time hm hv h₁ h₂)
    ((rat_neg.comp hm).prod hm) (step_time (f := f) hv ht) hs.polyBounded
    (fun i => interval_length (h₁ i) (h₂ i) (f i))
  exact rat_div' (rat_add' hr.fst' hr.snd') (const 2)

end Machine

/-- On malformed bounds, choose fixed admissible parameters. This lets
the same machine run in polynomial time on every encoded input. -/
def upper (m : ℚ) := if 1 ≤ m then m else 1
def accuracy (v : ℚ) := if 0 < v then v else 1

variable (M : DenseLP.Machine)

def estimate (rs : List Line) (g d : ℕ) (u : List Bool) (ε m r v : ℚ) :=
  Midpoint.Program.optimize (execute M rs g d u ε) (upper m) r (accuracy v)

section Time
variable {X : Type} {enc : X ↪ List Bool} {g d : X → ℕ}
    {ε m r v : X → ℚ} {rs : X → List Line} {u : X → List Bool}

theorem estimate_time (hs : ComputableInPolyTime rs enc (encList encLine))
    (hg : ComputableInPolyTime g enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hu : ComputableInPolyTime u enc encBits) (he : ComputableInPolyTime ε enc encRat)
    (hm : ComputableInPolyTime m enc encRat) (hr : ComputableInPolyTime r enc encRat)
    (hv : ComputableInPolyTime v enc encRat) :
    ComputableInPolyTime (fun i => estimate M (rs i) (g i) (d i) (u i) (ε i) (m i) (r i) (v i))
      enc encRat := by
  have ha : ComputableInPolyTime (fun i => upper (m i)) enc encRat :=
    ite_decide (rat_le' (const 1) hm) hm (const 1)
  have hb : ComputableInPolyTime (fun i => accuracy (v i)) enc encRat :=
    ite_decide (rat_lt' (const 0) hv) hv (const 1)
  have hw := rat_div' hb (rat_mul' (const 32) ha)
  have ht := rat_mul' (rat_div' hb (rat_mul' (const 16) ha)) hr
  have hp := fst enc encRat
  refine bisect_time (f := fun i b => execute M (rs i) (g i) (d i) (u i) (ε i) b
    (accuracy (v i) / (32 * upper (m i))) (accuracy (v i) / (16 * upper (m i)) * r i)) ha hb
    (execute_time M (hs.comp hp) (hg.comp hp) (hd.comp hp) (hu.comp hp) (he.comp hp)
      (snd _ _) (hw.comp hp) (ht.comp hp)) ?_ ?_
  · intro i
    unfold upper
    split <;> first | assumption | exact le_rfl
  · intro i
    unfold accuracy
    split <;> first | assumption | norm_num

end Time

def optimizeInput (i : Input) :=
  estimate M i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2.1
    i.2.2.2.2.2.2.1 i.2.2.2.2.2.2.2

theorem optimizeInput_time : ComputableInPolyTime (optimizeInput M) encInput encRat := by
  have h := id' (encIn := encInput)
  have hu := h.snd'.snd'.snd'
  have he := hu.snd'
  exact estimate_time M h.fst' h.snd'.fst' h.snd'.snd'.fst' hu.fst' he.fst'
    he.snd'.fst' he.snd'.snd'.fst' he.snd'.snd'.snd'

theorem estimate_correct {E G D : Type} [Fintype E] [DecidableEq E] [Fintype G] [Fintype D]
    (R : Program (E × Bool) E G D) (σ : E → ℝ) (U : Finset E)
    (hd : R.Data σ) (hc : Threshold.Coeffs R)
    {ε m r v : ℚ} (hε : (ε : ℝ) = R.ε) (hm : R.M ≤ (m : ℝ))
    (hr : (r : ℝ) = R.radius) (hv : 0 < v) (hu : v < 1) :
    |(estimate M (explicitRows R σ U) (Fintype.card G) (Fintype.card D)
      (RuntimeEntropy.code U) ε m r v : ℝ) - R.value σ U| ≤ v := by
  have h₁ : 1 ≤ m := by exact_mod_cast (one_le_M.trans hm : (1 : ℝ) ≤ m)
  rw [estimate,upper,ite_eq_left h₁,accuracy,ite_eq_left hv]
  exact hd.optimize_correct (EntropySFM.correct MoveSearch.SFM.minimizes E)
    (gls M R σ U hd hc hε) hm hr hv hu

end ThinTrees.RuntimeThreshold
