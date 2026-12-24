module

public import ThinTrees.OptTimeScan
public import ThinTrees.OptTimeBisection

@[expose] public section

/-! # Adaptive value-oracle implementation of the bin loop

Use a query tree for the external integer minimizer. The final retest
removes the cardinality correction from a fresh query at the answer.
The complete transcript includes this retest before every early exit.
-/

namespace ThinTrees.Midpoint.Program
open Optimization MoveSearch

variable {E B G : Type} [Fintype E] [DecidableEq E]

abbrev EntropyMin (E : Type) := Plan (Finset E) ℤ (Finset E)

def scoreOracle (K : B → Matrix (E × Bool) (E × Bool) ℚ) (z : B → E → ℚ)
    (U : Finset E) (ω : ℚ) (q : B × Finset E) :=
  Optimization.rounded (integerScore (K q.1) (z q.1) U (stepSize (Fintype.card E) ω)) q.2

variable (minimize : EntropyMin E)

def binPlan (j : B) : Plan (B × Finset E) ℤ (Finset E × ℤ) :=
  (minimize.tagQuery (Prod.mk j)).bind fun H =>
    .ask (j,H) (fun a => .done (H,a-correction H))

def entropyPlan : List B → Plan (B × Finset E) ℤ (Option (B × Finset E))
  | [] => .done none
  | j::js => (binPlan minimize j).bind fun out =>
    if out.2 < -2 then .done (some (j,out.1)) else entropyPlan js

variable (K : B → Matrix (E × Bool) (E × Bool) ℚ) (z : B → E → ℚ)
  (U : Finset E) {ω : ℚ}

theorem binPlan_run (j : B) (ω : ℚ) :
    let a := integerScore (K j) (z j) U (stepSize (Fintype.card E) ω)
    let H := minimize.run (Optimization.rounded a)
    (binPlan minimize j).run (scoreOracle K z U ω) = (H,a H) := by
  intro a H
  rw [binPlan, Plan.run_bind, Plan.run_tagQuery]
  change (H,Optimization.rounded a H - correction H) = (H,a H)
  rw [Optimization.rounded,add_sub_cancel_right]

theorem binPlan_log (j : B) (ω : ℚ) :
    let a := integerScore (K j) (z j) U (stepSize (Fintype.card E) ω)
    let H := minimize.run (Optimization.rounded a)
    (binPlan minimize j).logQueries (scoreOracle K z U ω) =
      (minimize.logQueries (Optimization.rounded a) ++ [H]).map (Prod.mk j) := by
  intro a H
  rw [binPlan,Plan.log_bind,Plan.run_tagQuery,Plan.log_tagQuery,List.map_append]
  rfl

theorem entropyPlan_spec (hω : 0 < ω) (js : List B) :
    let Q := entropyPlan minimize js
    let a := scoreOracle K z U ω
    Q.run a = (scanEntropy minimize.run U ω K z js).2 ∧
      Q.logQueries a = entropyRequests minimize.run minimize.logQueries U ω K z js := by
  induction js with
  | nil => exact ⟨rfl,rfl⟩
  | cons j js ih =>
    let h := ω / (16 * ((Fintype.card E:ℚ)+1)^2)
    have hh : 0 < h := by unfold h; positivity
    unfold h at hh
    simp only [entropyPlan, Plan.run_bind, Plan.log_bind, binPlan_log, binPlan_run, scanEntropy,
      entropyRequests,stepSize, threshold_integer hh]
    split
    · exact ⟨rfl,by simp [Plan.logQueries]⟩
    · exact ⟨ih.1, congrArg _ ih.2⟩

variable {K z U} {p : ℕ → ℕ} {b : ℕ}

/-- The charged evaluation uses the bounded rational search code at
every query and has exactly the same transcript as the specified score. -/
def boundedOracle (b : ℕ) (K : B → Matrix (E × Bool) (E × Bool) ℚ) (z : B → E → ℚ)
    (U : Finset E) (ω : ℚ) (q : B × Finset E) :=
  round (boundedScore b (K q.1) (z q.1) U ω q.2) + correction q.2

theorem Data.entropyPlan_cost (ht : SFMQueries minimize.logQueries p)
    {P : Program (E × Bool) E G B} {σ : E → ℝ} {X : Point (E × Bool) E G B}
    (hd : P.Data σ) (hx : P.Explicit σ U X)
    (hK : ∀ j, X.K j = realMatrix (K j)) (hZ : ∀ j, X.z j = fun e => (z j e : ℝ))
    (hk : ∀ j i k, Bits b (K j i k)) (hz : ∀ j e, Bits b (z j e)) (hw : Bits b ω)
    (hω : 0 < ω) (hm : Minimizer E minimize.run) (js : List B) :
    let Q := entropyPlan minimize js
    let oracle := boundedOracle b K z U ω
    let out := Q.run oracle
    Q.cost oracle ≤ passQueries p js.length (Fintype.card E) b ∧
      match out with
      | none => ∀ j ∈ js, ∀ F, -(ω:ℝ) ≤ P.margin U X j F
      | some (j,F) => j ∈ js ∧ P.margin U X j F < 0 := by
  have he : boundedOracle b K z U ω = scoreOracle K z U ω := by
    funext q
    obtain ⟨j,F⟩ := q
    have ps : (realMatrix (K j)).PosSemidef := hK j ▸ hx.psd j
    have hq := (boundedScore_spec (hk j) ps (hz j) hw hω U F).2.2.2.2.2.1
    exact congrArg (fun x => x + correction F) hq
  have hl := entropyPlan_spec minimize K z U hω js
  simp only [he, ← Plan.log_length, hl.1, hl.2]
  exact ⟨hd.pass_queries ht hx hK hZ hk hz hw hω hm js,
    (hd.scan_entropy hm hω hx hK hZ js).2⟩

end ThinTrees.Midpoint.Program
