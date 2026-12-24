module

public import ThinTrees.OptPrecision
public import ThinTrees.OptBisection

@[expose] public section

/-!
# Correctness of the value approximation in Lemma 3.6

The bisection is fully rational. The last result in this file also works for
irrational input by a classical choice of answers. The computational contract
for rational input is given separately in `OptEllipsoid`.
-/

noncomputable section
namespace ThinTrees.Midpoint.Program
open ThinTrees.Optimization

variable {E G B : Type*} [DecidableEq E] [Fintype E] [Fintype B]
  {P : Program (E × Bool) E G B} {σ : E → ℝ} {U : Finset E}
  {M ν : ℚ} {test : ℚ → Bool}

def Answers (P : Program (E × Bool) E G B) (σ : E → ℝ) (U : Finset E)
    (M ν : ℚ) (test : ℚ → Bool) : Prop :=
  ∀ β : ℚ, if test β then P.Accepted σ U β (ν / (32 * (M:ℝ))) else
    ¬P.ThresholdBall σ U β (ν / (16 * (M:ℝ)) * P.radius)

/-- Precision guarantee for any strategy giving valid threshold responses. -/
theorem Data.estimate (h : P.Data σ) (hm : P.M ≤ M) (hν : 0 < ν) (hu : ν < 1)
    (ht : P.Answers σ U M ν test) : |(bisect test M ν : ℝ) - P.value σ U| ≤ ν := by
  apply bisect_correct _ ((h.value_bound U).trans hm) hν
  intro β
  have ha := ht β
  have hv : (0:ℝ) < ν := by exact_mod_cast hν
  split <;> rename_i he <;> simp only [he, ↓reduceIte] at ha
  · exact h.accepted hm hv ha
  · exact h.excluded hm hv (by exact_mod_cast hu) ha

/-- Real feasibility semantics for the existential halving lemma. These
classical decisions do not give a runtime bound on irrational input. -/
theorem Data.real_answers (h : P.Data σ) (hm : P.M ≤ M) (hν : 0 < ν) (U : Finset E) :
    ∃ test, P.Answers σ U M ν test := by
  classical
  let ω := (ν:ℝ)/(32*M)
  let r := (ν:ℝ)/(16*M)*P.radius
  have hp : 0 < (M:ℝ) := lt_of_lt_of_le zero_lt_one (one_le_M.trans hm)
  have hv : (0:ℝ) < ν := by exact_mod_cast hν
  have hr : 0 ≤ r := mul_nonneg (by positivity) h.radius_pos.le
  have hw : 0 ≤ ω := by unfold ω; positivity
  refine ⟨fun β => decide (P.Accepted σ U β ω), fun β => ?_⟩
  simp only [decide_eq_true_eq]
  split
  · assumption
  rename_i hn
  rintro ⟨Z,hz,hb⟩
  have hc : Close Z Z r := by constructor <;> intros <;> simpa using hr
  obtain ⟨hf,ho⟩ := hb Z hz hc
  exact hn ⟨Z,hf.explicit,ho,fun j F => (neg_nonpos.mpr hw).trans (hf.margin j F)⟩

theorem rational_precision {δ : ℝ} (hd : 0 < δ) :
    ∃ ν : ℚ, 0 < ν ∧ ν < 1 ∧ (ν:ℝ) ≤ δ := by
  let n := ⌈1/δ + 2⌉₊
  have hn : 1/δ+2 ≤ (n:ℝ) := Nat.le_ceil _
  have h1 : 1 < (n:ℝ) := by linarith [one_div_pos.mpr hd]
  have hp : 1 < (n:ℚ) := by exact_mod_cast (show 1 < n by exact_mod_cast h1)
  refine ⟨1/n, by positivity, (div_lt_one (by linarith)).mpr hp, ?_⟩
  push_cast
  rw [div_le_iff₀ (by linarith : (0:ℝ)<n), mul_comm, ← div_le_iff₀ hd]
  linarith

theorem Data.real_estimate (h : P.Data σ) (U : Finset E) {δ : ℝ} (hd : 0 < δ) :
    ∃ q : ℚ, |(q : ℝ) - P.value σ U| ≤ δ := by
  let M := (⌈P.M⌉₊ : ℚ)
  have hm : P.M ≤ M := by unfold M; push_cast; exact Nat.le_ceil _
  obtain ⟨ν,hν,hu,hv⟩ := rational_precision hd
  obtain ⟨test,ht⟩ := h.real_answers hm hν U
  exact ⟨bisect test M ν, (h.estimate hm hν hu ht).trans hv⟩

end ThinTrees.Midpoint.Program
