module

public import ThinTrees.OptTimeScore
public import ThinTrees.OptTimeSearch
public import ThinTrees.OptOrdered

@[expose] public section

/-! # Value queries in an ordered separation pass

The external submodular minimizer supplies a transcript of the subsets it
asks for. We count the final retest at its answer, including when the
answer is a strict violation and the bin loop exits early.
-/

namespace ThinTrees.Optimization
open Finset

variable {E : Type*} [Fintype E] [DecidableEq E] {b : ℕ}
  {K : Matrix (E × Bool) (E × Bool) ℚ} {z : E → ℚ} {ω : ℚ}

/-- One query prepares h, evaluates the two sets of power comparisons
and the rational formula, then rounds and computes the correction. The
single determinant, passed to this calculation, is counted separately. -/
def valueWork (m b : ℕ) := stepWork m b +
  searchWork (principalBits m b) (stepWork m b) + scoreWork m b + 10

theorem value_poly {m w : ℕ → ℕ} (hm : Time.Poly m) (hw : Time.Poly w) :
    Time.Poly (fun n => valueWork (m n) (w n)) := by
  let t := step_poly hm hw
  let s := search_poly (principal_poly hm hw) t
  exact (((t.add s).add (scoreWork_poly hm hw)).add (.const 10))

/-- A rational evaluation with explicit search bounds for the logarithm.
The division by h is included in the arithmetic certificate. -/
def boundedScore (b : ℕ) (K : Matrix (E × Bool) (E × Bool) ℚ)
    (z : E → ℚ) (U : Finset E) (ω : ℚ) (F : Finset E) : ℚ :=
  let m := Fintype.card E
  let h := stepSize m ω
  let d := principal K F
  (16 * boundedLog (principalBits m b) (stepWork m b) d h - ∑ e ∈ F ∩ U, (z e)^2) / h

theorem boundedScore_spec (hk : ∀ i j, Bits b (K i j)) (hps : (realMatrix K).PosSemidef)
    (hz : ∀ e, Bits b (z e)) (hw : Bits b ω) (hω : 0 < ω) (U F : Finset E) :
    let m := Fintype.card E
    let h := stepSize m ω
    let d := principal K F
    let q := boundedScore b K z U ω F
    let a := integerScore K z U h
    let D := principalBits m b
    let L := stepWork m b
    let w := probeWork D L
    let I := fun x => x = d ∨ x = h
    Bits D d ∧ Work (fun x => x = ω) L h ∧
    (∀ i ∈ range (2*D), Work I w ((2:ℚ)^((i:ℤ)+1-D)) ∧ Work I w d) ∧
    (∀ i ∈ range (maxTerms D L), Work I w ((2:ℚ)^i) ∧
      Work I w (64*(|(readExponent D d:ℚ)|+1)/h)) ∧
    Work (scoreRead d ω z) (scoreWork m b) q ∧
    round q = a F ∧ (rounded a F).natAbs ≤ 2^scoreBits m b := by
  intro m h d q a D L w I
  have hd : Bits D d := principal_bits hk F
  have hp : 0 < d := principal_pos K F hps
  have hs : Work (fun x => x = ω) L h := step_work m hw rfl
  have hh : 0 < h := by unfold h stepSize; positivity
  obtain ⟨h₁,h₂⟩ := probes_work (I := I) hp hd hs.bits (.inl rfl) (.inr rfl)
  refine ⟨hd, hs, h₁, h₂, ?_, ?_, (score_bits hk hps hz hw hω U F).2⟩
  · change Work _ _ ((16 * boundedLog D L d h - ∑ e ∈ F ∩ U, (z e)^2) / h)
    rw [boundedLog_eq hp hd hh hs.bits]
    exact score_work hk hps hz hw hω U F
  · change round ((16 * boundedLog D L d h - ∑ e ∈ F ∩ U, (z e)^2) / h) = _
    rw [boundedLog_eq hp hd hh hs.bits]
    rfl

/-- The final rational comparison can be performed directly on the
integer answer, without multiplying by h. -/
theorem threshold_integer {h : ℚ} (hh : 0 < h) (x : ℤ) :
    h * (x:ℚ) < -2*h ↔ x < -2 := by
  rw [mul_comm, mul_lt_mul_iff_left₀ hh]
  exact_mod_cast Iff.rfl

end ThinTrees.Optimization

namespace ThinTrees.Midpoint.Program
open Optimization Finset

variable {E B G : Type*} [Fintype E] [DecidableEq E]
  {K : B → Matrix (E × Bool) (E × Bool) ℚ} {z : B → E → ℚ}
  {ω : ℚ} {b : ℕ}

/-- The query-count guarantee of the cited integer submodular minimizer.
The bound applies only to submodular, integer-valued inputs. -/
def SFMQueries (trace : (Finset E → ℤ) → List (Finset E)) (p : ℕ → ℕ) : Prop :=
  ∀ (f : Finset E → ℤ) (bits : ℕ),
    (∀ X Y, f (X ∪ Y) + f (X ∩ Y) ≤ f X + f Y) →
    (∀ F, (f F).natAbs ≤ 2^bits) → (trace f).length ≤ p (Fintype.card E + bits + 1)

/-- Every subset the determinant evaluator is asked for by the bin loop. -/
def entropyRequests (minimize : (Finset E → ℤ) → Finset E)
    (trace : (Finset E → ℤ) → List (Finset E)) (U : Finset E) (ω : ℚ)
    (K : B → Matrix (E × Bool) (E × Bool) ℚ) (z : B → E → ℚ) :
    List B → List (B × Finset E)
  | [] => []
  | j :: js =>
    let h := ω / (16 * ((Fintype.card E : ℚ)+1)^2)
    let a := integerScore (K j) (z j) U h
    let H := minimize (rounded a)
    let these := (trace (rounded a) ++ [H]).map (fun F => (j,F))
    if h * (a H : ℚ) < -2*h then these else these ++ entropyRequests minimize trace U ω K z js

theorem requests_per_scan {p : ℕ → ℕ} {trace : (Finset E → ℤ) → List (Finset E)}
    (ht : SFMQueries trace p)
    (hk : ∀ j i k, Bits b (K j i k)) (hps : ∀ j, (realMatrix (K j)).PosSemidef)
    (hz : ∀ j e, Bits b (z j e)) (hw : Bits b ω) (hω : 0 < ω)
    (minimize : (Finset E → ℤ) → Finset E) (U : Finset E) (js : List B) :
    let m := Fintype.card E
    let count := (scanEntropy minimize U ω K z js).1
    (entropyRequests minimize trace U ω K z js).length ≤ count * (p (m + scoreBits m b + 1) + 1) := by
  induction js with
  | nil => simp [entropyRequests,scanEntropy]
  | cons j js ih =>
    obtain ⟨hsub,hsz⟩ := bounded_submodular (hk j) (hps j) (hz j) hw hω U
    have hi := ht _ _ hsub hsz
    simp only [entropyRequests, scanEntropy]
    split
    · simpa [stepSize] using Nat.add_le_add_right hi 1
    · rw [List.length_append, List.length_map, List.length_append, List.length_singleton]
      dsimp only
      rw [Nat.succ_mul,add_comm (_ + 1)]
      exact Nat.add_le_add ih (Nat.add_le_add_right hi 1)

def passQueries (p : ℕ → ℕ) (t m b : ℕ) := t * (p (m + scoreBits m b + 1) + 1)

theorem passQueries_poly {p t m b : ℕ → ℕ}
    (hp : Time.Poly p) (ht : Time.Poly t) (hm : Time.Poly m) (hb : Time.Poly b) :
    Time.Poly (fun n => passQueries p (t n) (m n) (b n)) :=
  ht.mul ((hp.comp ((hm.add (scoreBits_poly hm hb)).add (.const 1))).add (.const 1))

theorem Data.pass_queries {p : ℕ → ℕ} {trace : (Finset E → ℤ) → List (Finset E)}
    (ht : SFMQueries trace p) {P : Program (E × Bool) E G B} {σ : E → ℝ}
    {U : Finset E} {X : Point (E × Bool) E G B}
    (hd : P.Data σ) (hx : P.Explicit σ U X)
    (hK : ∀ j, X.K j = realMatrix (K j)) (hZ : ∀ j, X.z j = fun e => (z j e : ℝ))
    (hk : ∀ j i k, Bits b (K j i k)) (hz : ∀ j e, Bits b (z j e)) (hw : Bits b ω)
    (hω : 0 < ω) {minimize : (Finset E → ℤ) → Finset E} (hm : Minimizer E minimize) (js : List B) :
    (entropyRequests minimize trace U ω K z js).length ≤
      passQueries p js.length (Fintype.card E) b := by
  have ps (j : B) : (realMatrix (K j)).PosSemidef := hK j ▸ hx.psd j
  exact (requests_per_scan ht hk ps hz hw hω minimize U js).trans
    (Nat.mul_le_mul_right _ (hd.scan_entropy hm hω hx hK hZ js).1)

end ThinTrees.Midpoint.Program
