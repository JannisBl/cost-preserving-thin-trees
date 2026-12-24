module

public import ThinTrees.RuntimeTerminal
public import ThinTrees.RuntimePriceData
public import ThinTrees.RuntimeEllipsoidCollect

@[expose] public section

/-! # Binary weak optimization of the explicit terminal SDP

Use the chart of the deletion problem, including its fixed coordinates.
Read the exponent from the number of pivots, the objective length, and
the bit widths of C and the requested error. Decode just the permitted
coordinates of the winning rational center. -/

namespace ThinTrees.RuntimeTerminal
open RuntimeEllipsoid Midpoint Midpoint.SDP Midpoint.SDP.Ellipsoid
open Turing.MultiTapeTM ComputableInPolyTime

abbrev Input := ProgramData × Vec × Vec × List Bool × ℚ × ℚ
abbrev encInput := encProd encProgram (encProd encVec
  (encProd encVec (encProd encBits (encProd encRat encRat))))

def bound (a : Input) :=
  256 + 6 * a.1.2.2.length + a.2.1.length +
    width a.2.2.2.2.1 + width a.2.2.2.2.2

variable (M : DenseLP.Machine)

def compute (a : Input) :=
  Runtime.Blocks.filterVec a.2.2.2.1 (solve M (a.1,bound a,a.2.1,a.2.2.1))

theorem bound_time : ComputableInPolyTime bound encInput encUnary := by
  have ha := id' (encIn := encInput)
  have hw := ha.snd'.snd'.snd'.snd'
  exact unary_add' (unary_add' (unary_add' (unary_add' (const 256)
    (unary_mul' (const 6) ha.fst'.snd'.snd'.length_list')) ha.snd'.fst'.length_list')
      (width_time.comp hw.fst')) (width_time.comp hw.snd')

theorem compute_time : Runtime.RunsInPolyTime encInput encVec (compute M) := by
  have h := id' (encIn := encInput)
  have hq := h.fst'.prod (bound_time.prod (h.snd'.fst'.prod h.snd'.snd'.fst'))
  exact Runtime.runs_iff.mpr (Runtime.Blocks.filter_time h.snd'.snd'.snd'.fst'
    ((Runtime.runs_iff.mp (solve_time M)).comp hq))

noncomputable section

variable {V E G D : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  (e : Fin (Fintype.card (K V E)) ≃ K V E) (u : V ≃ Fin (Fintype.card V))
  (P : Midpoint.Program V E G D) (σ : E → ℝ) (g : V)

def active : K V E → Bool
  | .inl i => decide (σ i = 1)
  | .inr t => decide (SDP.Distinct t)

def result (y : RationalVariables V E) := vector e (Sum.elim y.d y.α)

def request (c δ : ℚ) : Input :=
  (program e u P σ g,vector e (prices P σ),vector e (start σ),List.ofFn (active σ ∘ e),c,δ)

lemma bound_eq (c δ : ℚ) : bound (request e u P σ g c δ) = exponent V E c δ := by
  simp [bound,request,program,vector_length,exponent,width,Threshold.width]

omit [DecidableEq E] in
lemma decode_eq (y : K V E → ℚ) :
    Runtime.Blocks.filterVec (List.ofFn (active σ ∘ e)) (vector e y) =
      result e (SDP.Ellipsoid.answer σ y) := by
  simp only [Runtime.Blocks.filterVec,vector,result,List.length_ofFn,Runtime.tabulate_eq,Runtime.lookup,
    Function.comp_def]
  apply congrArg List.ofFn
  ext i
  cases e i <;> simp [active,SDP.Ellipsoid.answer]

variable {c ε : ℚ} (hc : (c:ℝ) = P.C) (he : (ε:ℝ) = P.ε)
include hc he

lemma compute_eq (δ : ℚ) :
    compute M (request e u P σ g c δ) =
      result e (solution P σ (oracle P σ g) (exponent V E c δ)) := by
  rw [compute,bound_eq]
  simp only [request,solve_eq M e u P σ g hc he,decode_eq]
  rfl

/-- The time bound applies to all explicit binary data. The postcondition
applies to every valid deletion SDP and every positive binary tolerance.
It compares the actual decoded answer with all real feasible points. -/
theorem weak_optimization (δ : ℚ) (hδ : 0 < δ) (hs : Setup P g)
    (hn : ∑ i, P.p i = 1) (p : E → ℚ) (hp : ∀ i, (p i : ℝ) = P.p i) :
    Runtime.RunsInPolyTime encInput encVec (compute M) ∧
    ∃ y : RationalVariables V E, compute M (request e u P σ g c δ) = result e y ∧
      Primal P σ y.real ∧ ∀ X, Primal P σ X → bill P.p y.real.d ≤ bill P.p X.d + δ := by
  refine ⟨compute_time M,_,compute_eq M e u P σ g hc he δ,?_⟩
  refine solution_spec P σ (oracle P σ g) _ g hs p hp ?_ δ
    (fun _ hx => ball hs hn hc hδ hx)
  intro x
  have h := oracle_spec P σ g c ε hc he x
  cases hx : oracle P σ g x <;> rw [hx] at h <;> exact h

theorem reference (δ : ℚ) (hg : ground? P = some g) :
    compute M (request e u P σ g c δ) = result e (SDP.Ellipsoid.solve P σ δ) := by
  have hrat : rational P.C = c := Rat.cast_injective (α := ℝ) ((rational_eq hc).trans hc.symm)
  rw [compute_eq M e u P σ g hc he,SDP.Ellipsoid.solve,hg,hrat]

end
end ThinTrees.RuntimeTerminal
