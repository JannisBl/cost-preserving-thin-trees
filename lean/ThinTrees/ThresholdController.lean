module

public import ThinTrees.ThresholdSearch
public import ThinTrees.ThresholdCoordinates
public import ThinTrees.SFMOracles

@[expose] public section

/-! Central-cut feasibility on the midpoint slice. The ellipsoid lives in
the ambient coordinate space. A query is first mapped into the affine
slice, and an outward normal is returned in the ambient coordinates.
The supplied separation procedure sees a single query, with no volume
or query-budget postcondition. -/

noncomputable section
namespace ThinTrees.Threshold
open Matrix SmoothedSDP.Ellipsoid Midpoint Midpoint.Program

variable {E G D : Type} [Fintype E] [DecidableEq E] [Fintype G] [Fintype D]
  (P : Program (E × Bool) E G D) (σ : E → ℝ) (U : Finset E)

abbrev Procedure (E G D : Type) := ℚ → ℚ → Oracle (Chart.K E G D)

/-- A response at one rational query. A rejection must retain every
point satisfying the exact threshold, including those on its boundary. -/
def Separates (O : Procedure E G D) : Prop :=
  ∀ β ω : ℚ, 0 < ω → ω < 1 → ∀ x : Chart.K E G D → ℚ,
    let X := Chart.decode P σ U (embed x)
    P.Slice σ U X → RationalBins X → P.Reply σ U β ω X →
    match O β ω x with
    | none => P.Explicit σ U X ∧ β ≤ P.objective X.N X.s ∧ ∀ j F, -(ω:ℝ) ≤ P.margin U X j F
    | some g => ∀ w : Chart.K E G D → ℝ,
      let W := Chart.decode P σ U w
      P.Feasible σ U W → β ≤ P.objective W.N W.s → embed g ⬝ᵥ (w - embed x) < 0

open scoped Classical

def execute (ε : ℚ) (O : Procedure E G D) (β ω r : ℚ) :=
  test (O β ω) (precision ε r (Fintype.card (Chart.K E G D)))

theorem gls {ε : ℚ} (hε : (ε:ℝ) = P.ε) (hs : ∀ i, σ i = 1 ∨ σ i = -1)
    (O : Procedure E G D) (ho : Separates P σ U O) : P.GLS σ U (execute ε O) := by
  intro β ω r hω hu hr hb hsep
  let d := Fintype.card (Chart.K E G D)
  let B := precision ε r d
  have answer (x) := ho β ω hω hu x (Chart.slice P σ U _)
    (Chart.rational P σ U hs x)
    (hsep _ (Chart.slice P σ U _) (Chart.rational P σ U hs x))
  split
  · rename_i h
    obtain ⟨x,hx⟩ := accepted (o := O β ω) (B := B) h
    have ha := answer x
    rw [hx] at ha
    exact ⟨_,ha⟩
  rename_i h
  rintro ⟨Z,hZ,ht⟩
  have hzero : Close Z Z r := by
    have hr' : (0:ℝ) ≤ r := by exact_mod_cast hr.le
    constructor <;> intros <;> simpa using hr'
  have hz : Chart.pack Z ⬝ᵥ Chart.pack Z ≤ ((2:ℝ)^B)^2 := by
    refine (Chart.norm (hb _ (ht Z hZ hzero).1)).trans ?_
    have ha := P.A_pos
    apply pow_le_pow_left₀ (by positivity)
    simpa only [hε, A, d, B] using precision_outer ε r d
  refine rejected (o := O β ω) (B := B) (Bool.eq_false_iff.mpr h) _ hz ?_
  intro x g hg w hw
  have he (i) : |w i - Chart.pack Z i| ≤ (r:ℝ) := by
    let v := w - Chart.pack Z
    have hi : v i * v i ≤ v ⬝ᵥ v :=
      Finset.single_le_sum (f := fun j => v j*v j) (fun j _ => mul_self_nonneg _)
        (Finset.mem_univ i)
    rw [← sq] at hi
    exact (sq_le_sq.mp (hi.trans hw)).trans
      ((abs_of_pos (by positivity : 0 < ((2:ℝ)^B)⁻¹)).le.trans (precision_inner ε r d hr))
  obtain ⟨hf,hm⟩ := ht _ (Chart.slice P σ U w) (Chart.close hZ hs he)
  have ha := answer x
  rw [hg] at ha
  exact ha w hf hm

end ThinTrees.Threshold

namespace ThinTrees.PrizeAlgorithm
open Marginal Midpoint MoveSearch Threshold

/-- Local solver obligations still needed by the numerical prize algorithm.
The threshold routine takes one queried center at a time. The ellipsoid
controller, stopping rule and proof of ball exclusion are supplied here. -/
structure LocalSolvers (m : ℕ) where
  check {O : Label m} {G D : Type} [Fintype G] [Fintype D] :
    Program (↥O × Bool) ↥O G D → Label m → Label m → Procedure ↥O G D
  separate {O : Label m} {G D : Type} [Fintype G] [Fintype D]
    (P : Program (↥O × Bool) ↥O G D) (ord : Active.Order O) : P.RootSetup ord →
    RationalData P → (∀ e, P.left e = (e,false)) → (∀ e, P.right e = (e,true)) →
    ∀ U R, Separates P (signs O R) (free O U) (check P U R)
  solve {O : Label m} {G D : Type} : Program (↥O × Bool) ↥O G D → Solver O
  dkv {O : Label m} {G D : Type} [Fintype G] [Fintype D]
    (P : Program (↥O × Bool) ↥O G D) (ord : Active.Order O) : P.RootSetup ord →
    RationalData P → 1 ≤ P.C → ∀ R g, SDP.DKV P (signs O R) g (solve P R)

namespace LocalSolvers

variable {m : ℕ} (L : LocalSolvers m) {O : Label m} {G D : Type}
    (P : Program (↥O × Bool) ↥O G D)
open scoped Classical

/-- The abstract interface quantifies over all index types and stores
rational data by its real embedding. Use finite enumerations and the
unique rational representative on the promised inputs. -/
def tests : Tests m :=
  if h : Nonempty (Fintype G × Fintype D) then
    letI := h.some.1
    letI := h.some.2
    fun U R => execute (Function.invFun (fun q : ℚ => (q:ℝ)) P.ε) (L.check P U R)
  else fun _ _ _ _ _ => false

theorem gls [Fintype G] [Fintype D] (ord : Active.Order O)
    (h : P.RootSetup ord) (hd : RationalData P)
    (hl : ∀ e, P.left e = (e,false)) (hr : ∀ e, P.right e = (e,true)) (U R : Label m) :
    P.GLS (signs O R) (free O U) (L.tests P U R) := by
  have hn : Nonempty (Fintype G × Fintype D) := ⟨inferInstance,inferInstance⟩
  have he : ((Function.invFun (fun q : ℚ => (q:ℝ)) P.ε : ℚ) : ℝ) = P.ε :=
    Function.invFun_eq hd.2.1
  unfold tests
  rw [dite_eq_left hn]
  have hg : hn.some.1 = (inferInstance : Fintype G) := Subsingleton.elim _ _
  have hb : hn.some.2 = (inferInstance : Fintype D) := Subsingleton.elim _ _
  rw [hg,hb]
  refine Threshold.gls P (signs O R) (free O U) he ?_ _ (L.separate P ord h hd hl hr U R)
  intro e
  unfold signs
  split <;> simp

def numerical : NumericalOracles m where
  tests := L.tests
  solve := L.solve
  gls P := L.gls P
  dkv := L.dkv

end LocalSolvers
end ThinTrees.PrizeAlgorithm
