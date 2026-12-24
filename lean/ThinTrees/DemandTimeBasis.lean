module

public import ThinTrees.DemandTable
public import ThinTrees.OptTimeDet
public import ThinTrees.TimePoly

@[expose] public section

/-! # Width of a basic solution of a sparse demand table

The generic LP solver may report infeasibility. Otherwise it returns an
optimal basic point. Its active constraints are rows of the given table
and zero lower bounds. Repetitions in either list of a row contribute
their full multiplicity. Cramer's rule then bounds every coordinate.
-/

noncomputable section
namespace ThinTrees.Site.Demand.Table
open Matrix Optimization
open scoped Classical

variable {V R : Type} [Fintype V] {T : Table V R} {x : V → ℚ} {d w : ℕ}

def coefficient (T : Table V R) : V ⊕ R → V → ℚ
  | .inl u, v => if u = v then 1 else 0
  | .inr r, v => ((T.rows r).left.count v:ℚ) - (T.rows r).right.count v

def rhs (T : Table V R) : V ⊕ R → ℚ
  | .inl _ => 0
  | .inr r => if (T.rows r).one then 1 else 0

def Basic (T : Table V R) (x : V → ℚ) : Prop :=
  ∃ j : V → V ⊕ R, let B : Matrix V V ℚ := Matrix.of fun i => T.coefficient (j i)
    B.det ≠ 0 ∧ B *ᵥ x = fun i => T.rhs (j i)

/-- Generic exact LP with basic output, including a specification for
infeasible tables through the parent solver. -/
structure BasicSolver extends Solver where
  basic {V R : Type} [Fintype V] [Fintype R] (T : Table V R) {x : V → ℚ} :
    toSolver.run T = some x → T.Basic x

def basisWidth (d w : ℕ) := detBits d (w+w+1) + detBits d (w+w+1)

theorem basisWidth_poly {f g : ℕ → ℕ} (hf : Time.Poly f) (hg : Time.Poly g) :
    Time.Poly (fun s => basisWidth (f s) (g s)) := by
  unfold basisWidth detBits
  repeat' first | exact hf | exact hg | exact Time.Poly.const _ | apply Time.Poly.pow
                | apply Time.Poly.add | apply Time.Poly.mul

omit [Fintype V] in
theorem coefficient_bits (hw : ∀ i, (T.rows i).left.length + (T.rows i).right.length ≤ w)
    (r : V ⊕ R) (v : V) : Bits (w+w+1) (T.coefficient r v) := by
  cases r with
  | inl i =>
    have he : Bits 0 (T.coefficient (.inl i) v) := by
      rw [coefficient]
      split <;> unfold Bits <;> decide
    exact he.mono (Nat.zero_le _)
  | inr i =>
    have hl := List.count_le_length (a := v) (l := (T.rows i).left)
    have hr := List.count_le_length (a := v) (l := (T.rows i).right)
    have := hw i
    rw [coefficient]
    exact ((Bits.natural _).mono (by omega)).sub ((Bits.natural _).mono (by omega))

omit [Fintype V] in
theorem rhs_bits (T : Table V R) (r : V ⊕ R) : Bits 0 (T.rhs r) := by
  cases r with
  | inl => rw [rhs]; unfold Bits; decide
  | inr => rw [rhs]; split <;> unfold Bits <;> decide

theorem Basic.bits (h : T.Basic x) (hd : Fintype.card V ≤ d)
    (hw : ∀ i, (T.rows i).left.length + (T.rows i).right.length ≤ w)
    (v : V) : Bits (basisWidth d w) (x v) := by
  obtain ⟨j,hn,hm⟩ := h
  let B : Matrix V V ℚ := Matrix.of fun i => T.coefficient (j i)
  let y := fun i => T.rhs (j i)
  have hb (i k) : Bits (w+w+1) (B i k) := coefficient_bits hw (j i) k
  have hc (i k) : Bits (w+w+1) (B.updateCol v y i k) := by
    by_cases h : k = v
    · subst k
      simpa [y] using (T.rhs_bits (j i)).mono (Nat.zero_le (w+w+1))
    simpa [h] using hb i k
  have he : B.cramer y = B.det • x := by
    change B *ᵥ x = y at hm
    rw [cramer_eq_adjugate_mulVec,← hm,mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec]
  have hv := congrFun he v
  rw [cramer_apply,Pi.smul_apply,smul_eq_mul] at hv
  have hd' := detBits_mono hd (le_refl (w+w+1))
  have hl := ((det_bits hc).mono hd').div ((det_bits hb).mono hd')
  rw [hv,mul_div_cancel_left₀ _ hn] at hl
  exact hl

theorem BasicSolver.output (lp : BasicSolver) [Fintype R] (he : lp.run T = some x)
    (hd : Fintype.card V ≤ d)
    (hw : ∀ i, (T.rows i).left.length + (T.rows i).right.length ≤ w)
    (v : V) : Bits (basisWidth d w) (x v) :=
  (lp.basic T he).bits hd hw v

end ThinTrees.Site.Demand.Table
