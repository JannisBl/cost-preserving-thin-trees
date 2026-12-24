module

public import ThinTrees.OptTimeDet
public import ThinTrees.OptTimeLog
public import ThinTrees.TimePoly

@[expose] public section

/-! # Cost and binary size of one integer submodular value query

Besides a single determinant of dimension at most 2m, evaluating a score
requires two bounded searches for the logarithm, the rational arithmetic
below, rounding once and adding the cardinality correction. The bounds
are uniform over all subsets, including sets selected adaptively.
-/

namespace ThinTrees.Optimization
open Finset

variable {E : Type*} [Fintype E] [DecidableEq E] {b : ℕ}
  {K : Matrix (E × Bool) (E × Bool) ℚ} {z : E → ℚ} {ω : ℚ}

def stepSize (m : ℕ) (ω : ℚ) := ω / (16 * ((m:ℚ)+1)^2)

def stepWork (m b : ℕ) := (b+1) + (17 + (2+2*(m+3))+1) + 1

theorem step_work {I : ℚ → Prop} (m : ℕ) (hw : Bits b ω) (hi : I ω) :
    Work I (stepWork m b) (stepSize m ω) := by
  have h16 : Work I 17 16 := by simpa using Work.nat (I := I) 16
  have hm : Work I (m+2) ((m:ℚ)+1) := by simpa using Work.nat (I := I) (m+1)
  exact (Work.read hi hw).div (h16.mul (hm.pow 2))

def scoreWork (m b : ℕ) :=
  let W := logWork (principalBits m b) (stepWork m b)
  (17+W+1 + (1 + m*(2+2*(b+2)+1)) + 1) + stepWork m b + 1

def scoreBits (m b : ℕ) := scoreWork m b + 1 + (1+m+(m+m+1)) + 1

def scoreRead (d ω : ℚ) (z : E → ℚ) (x : ℚ) : Prop := x=d ∨ x=ω ∨ ∃ e, x=z e

theorem score_work (hk : ∀ i j, Bits b (K i j)) (hps : (realMatrix K).PosSemidef)
    (hz : ∀ e, Bits b (z e)) (hw : Bits b ω) (hω : 0 < ω) (U F : Finset E) :
    let m := Fintype.card E
    let h := stepSize m ω
    let d := principal K F
    Work (scoreRead d ω z) (scoreWork m b)
      ((16 * approxLog d h - ∑ e ∈ F ∩ U, (z e)^2) / h) := by
  intro m h d
  let I := scoreRead d ω z
  have hh : Work I (stepWork m b) h := step_work m hw (.inr (.inl rfl))
  have hp : 0 < h := by unfold h stepSize; positivity
  have hl : Work I (logWork (principalBits m b) (stepWork m b)) (approxLog d h) :=
    log_work (principal_pos K F hps) (principal_bits hk F) hp hh.bits (.inl rfl)
  have ht (e : E) (_ : e ∈ F ∩ U) : Work I (2+2*(b+2)) ((z e)^2) :=
    (Work.read (I := I) (.inr (.inr ⟨e,rfl⟩)) (hz e)).pow 2
  have hs : Work I (1+m*(2+2*(b+2)+1)) (∑ e ∈ F ∩ U, (z e)^2) := by
    apply (Work.sum _ _ ht).mono
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_le_univ _)) _
  have h16 : Work I 17 16 := by simpa using Work.nat (I := I) 16
  exact ((h16.mul hl).sub hs).div hh

omit [DecidableEq E] in
theorem correction_bits (F : Finset E) :
    let m := Fintype.card E
    Bits (1+m+(m+m+1)) (correction F:ℚ) := by
  intro m
  have hm : Bits m (m:ℚ) := Bits.natural _
  have hf : Bits m (F.card:ℚ) := (Bits.natural _).mono (card_le_univ F)
  have ht : Bits 1 2 := by unfold Bits; decide
  unfold correction
  push_cast
  exact (ht.mul hf).mul (hm.sub hf)

theorem score_bits (hk : ∀ i j, Bits b (K i j)) (hps : (realMatrix K).PosSemidef)
    (hz : ∀ e, Bits b (z e)) (hw : Bits b ω) (hω : 0 < ω) (U F : Finset E) :
    let m := Fintype.card E
    let a := integerScore K z U (stepSize m ω)
    (a F).natAbs ≤ 2^(scoreWork m b+1) ∧ (rounded a F).natAbs ≤ 2^scoreBits m b := by
  intro m a
  have ha : (a F).natAbs ≤ 2^(scoreWork m b+1) :=
    (score_work hk hps hz hw hω U F).bits.round_le
  have hr : Bits (scoreBits m b) ((rounded a F:ℤ):ℚ) := by
    rw [rounded, Int.cast_add]
    exact (Bits.integer ha).add (correction_bits F)
  exact ⟨ha, by simpa using hr.1⟩

/-- The same integer function has bounded representation size and the
submodularity needed to invoke the external minimizer. -/
theorem bounded_submodular (hk : ∀ i j, Bits b (K i j)) (hps : (realMatrix K).PosSemidef)
    (hz : ∀ e, Bits b (z e)) (hw : Bits b ω) (hω : 0 < ω) (U : Finset E) :
    let m := Fintype.card E
    let f := rounded (integerScore K z U (stepSize m ω))
    (∀ X Y, f (X ∪ Y) + f (X ∩ Y) ≤ f X + f Y) ∧
    (∀ F, (f F).natAbs ≤ 2^scoreBits m b) :=
  ⟨(rational_query K z U _ hps hω rfl).1, fun F => (score_bits hk hps hz hw hω U F).2⟩

open ThinTrees.Time
variable {m w : ℕ → ℕ}

theorem principal_poly (hm : Poly m) (hw : Poly w) :
    Poly (fun n => principalBits (m n) (w n)) := by
  let d := hm.mul (.const 2)
  let c := hw.add (.const 1)
  exact (d.pow 2).add (((c.mul (d.mul d)).add c).mul d)

theorem step_poly (hm : Poly m) (hw : Poly w) : Poly (fun n => stepWork (m n) (w n)) := by
  exact ((hw.add (.const 1)).add (((Time.Poly.const 17).add
    ((Time.Poly.const 2).add ((Time.Poly.const 2).mul (hm.add (.const 3))))).add (.const 1))).add (.const 1)

theorem series_poly (hm : Poly m) (hw : Poly w) :
    Poly (fun n => seriesWork (m n) (w n)) := by
  let j := (Time.Poly.const 2).mul hw
  let a := (Time.Poly.const 2).mul (hm.add (.const 3))
  let t := ((Time.Poly.const 2).add ((j.add (.const 1)).mul (a.add (.const 2)))).add (j.add (.const 2))
  exact ((Time.Poly.const 3).add ((Time.Poly.const 1).add
    (hw.mul ((t.add (.const 1)).add (.const 1))))).add (.const 1)

theorem log_poly (hm : Poly m) (hw : Poly w) :
    Poly (fun n => logWork (m n) (w n)) := by
  let N := ((Time.Poly.const 6).add hm).add hw
  let y := ((hm.add (.const 1)).add ((Time.Poly.const 5).add (hm.mul (.const 4)))).add (.const 1)
  exact ((((hm.add (.const 1)).add (series_poly (.const 3) N)).add (.const 1)).add
    (series_poly y N)).add (.const 1)

theorem scoreWork_poly (hm : Poly m) (hw : Poly w) :
    Poly (fun n => scoreWork (m n) (w n)) := by
  let t := step_poly hm hw
  let l := log_poly (principal_poly hm hw) t
  let a := ((Time.Poly.const 2).add ((Time.Poly.const 2).mul (hw.add (.const 2)))).add (.const 1)
  let z := (Time.Poly.const 1).add (hm.mul a)
  exact ((((((Time.Poly.const 17).add l).add (.const 1)).add z).add (.const 1)).add t).add (.const 1)

theorem scoreBits_poly (hm : Poly m) (hw : Poly w) :
    Poly (fun n => scoreBits (m n) (w n)) := by
  let c := ((Time.Poly.const 1).add hm).add ((hm.add hm).add (.const 1))
  exact (((scoreWork_poly hm hw).add (.const 1)).add c).add (.const 1)

end ThinTrees.Optimization
