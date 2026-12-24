module

public import ThinTrees.ExecThreshold
public import ThinTrees.RuntimeHalfGuard

@[expose] public section

/-! # Weak optimization with generated coordinate and row orders

An encoding uses one common ordering for the rows, the entropy scans
and the two child estimates. Its specification quantifies over all
free and positive sets before any of the moves are computed. -/

namespace ThinTrees.ExecTemplate
open Midpoint Midpoint.Program Marginal
open RuntimeThreshold (Template Description valueAt realize)
open RuntimeEntropy.ChartOrder (Index)
open RuntimeEllipsoid (vector)
open ThinTrees.Runtime (maskOf)
open Threshold (Row)

variable (M : DenseLP.Machine) {m : ℕ} {O : Label m}
    {G D : Type} [Fintype G] [Fintype D]

def Represents (R : Program (↥O × Bool) ↥O G D) (t : Description) : Prop :=
  ∃ (e : Index ↥O) (g : Index G) (d : Index D) (rs : List (Row ↥O G D)),
    (∀ r, r ∈ rs) ∧ t.1 = List.ofFn (fun i => (e.symm i).val.val) ∧
    ∃ f : Row ↥O G D → Template, t.2 = rs.map f ∧
    ∀ (U S : Label m) b x r y,
      valueAt M b (vector (chart e g d).symm x) (realize (maskOf U) (maskOf S) (f r))
        (vector (chart e g d).symm y) = eval e R (signs O S) (free O U) b x r y

def oracle (t : Description) (ng nd : ℕ) (ε : ℚ) : MoveSearch.Tests m :=
  fun U S => RuntimeThreshold.execute M (t.2.map (realize (maskOf U) (maskOf S)))
    ng nd (RuntimeThreshold.restrict t.1 (maskOf U)) ε

variable {M} {R : Program (↥O × Bool) ↥O G D} {t : Description} {ε : ℚ}
  (ht : Represents M R t)

include ht in
theorem Represents.gls (hd : ∀ S, R.Data (signs O S)) (hc : Threshold.Coeffs R)
    (hε : (ε:ℝ) = R.ε) (U S : Label m) :
    R.GLS (signs O S) (free O U) (oracle M t (Fintype.card G) (Fintype.card D) ε U S) := by
  obtain ⟨e,g,d,rs,hall,hi,f,hr,hf⟩ := ht
  have hu : RuntimeThreshold.restrict t.1 (maskOf U) =
      RuntimeEntropy.Ordered.code e (free O U) := by
    simp only [RuntimeThreshold.restrict,hi,List.map_ofFn,Function.comp_def,Runtime.mask_lookup,
      RuntimeEntropy.Ordered.code_eq,free,Finset.mem_subtype]
  rw [oracle,hu,hr,List.map_map]
  exact ExecTemplate.gls e g d R _ _ rs hall (hd S) hc M _ (hf U S) hε

include ht in
theorem Represents.estimate {b : ℚ} (r : ℚ) (hε : (ε:ℝ) = R.ε)
    (hb : R.M ≤ (b:ℝ)) (ho : O.Nonempty) (U S : Label m) :
    RuntimeThreshold.dynamic M t (Fintype.card G) (Fintype.card D)
      (maskOf U) (maskOf S) ε b r =
    MoveSearch.estimate (oracle M t (Fintype.card G) (Fintype.card D) ε) b r ε O U S := by
  obtain ⟨e,_,_,_,_,hi,_⟩ := ht
  have hn : (RuntimeThreshold.restrict t.1 (maskOf U)).length = O.card := by
    simp [RuntimeThreshold.restrict,hi]
  have h₁ : 1 ≤ b := by exact_mod_cast (one_le_M.trans hb : (1 : ℝ) ≤ b)
  have he : 0 < ε := by exact_mod_cast (hε.symm ▸ R.eps_pos : (0 : ℝ) < ε)
  have hsize := Finset.card_pos.mpr ho
  have hv : 0 < ε^2 / (16 * (O.card : ℚ)) := by positivity
  rw [RuntimeThreshold.dynamic,RuntimeThreshold.halfEstimate,hn,RuntimeThreshold.estimate,
    RuntimeThreshold.upper,ite_eq_left h₁,RuntimeThreshold.accuracy,ite_eq_left hv]
  rfl

include ht in
theorem Represents.scores {b : ℚ} (r : ℚ) (p : QVector m) (hε : (ε:ℝ) = R.ε)
    (hb : R.M ≤ (b:ℝ)) (ho : O.Nonempty) :
    Runtime.Decision.Good M ((List.ofFn p,maskOf O),t,Fintype.card G,Fintype.card D,ε,b,r)
      (MoveSearch.estimated p ε O
        (MoveSearch.estimate (oracle M t (Fintype.card G) (Fintype.card D) ε) b r ε O)) := by
  intro U S
  simp only [Runtime.Decision.score,Runtime.Decision.value_eq,MoveSearch.estimated,
    ht.estimate r hε hb ho]

end ThinTrees.ExecTemplate
