module

public import ThinTrees.LibraryNumerical
public import ThinTrees.TerminalSize

@[expose] public section

/-! The terminal answer width in the parameters of the actual prize
transcript. The estimate uses the coefficient and tolerance read by
that particular call, with no assumptions about a runtime ledger. -/

noncomputable section
namespace ThinTrees.PrizeAlgorithm
open Optimization Marginal Midpoint MoveSearch
open Midpoint.SDP.Ellipsoid

def libraryOracles (m : ℕ) : Oracles m :=
  (verifiedNumerical m).oracles SFM.minimize SFM.minimizes

def terminalInputBound (b : ℕ) :=
  3 * levelBound b + (coefficientWork (levelBound b) + 1) + (terminalWidth b + 1)

theorem terminalInputBound_poly : Time.Poly terminalInputBound :=
  (((Time.Poly.const 3).mul level_poly).add
    ((coefficient_poly.comp level_poly).add (.const 1))).add (terminalWidth_poly.add (.const 1))

def terminalOutputBound (b : ℕ) := solutionBound (terminalInputBound b)

theorem terminalOutputBound_poly : Time.Poly terminalOutputBound :=
  solutionBound_poly.comp terminalInputBound_poly

theorem width_of_bits {b : ℕ} {q : ℚ} (h : Bits b q) : Threshold.width q ≤ b + 1 := by
  have hl : (2:ℕ)^b < 2^(b+1) := by
    rw [pow_succ]
    have : 0 < (2:ℕ)^b := by positivity
    omega
  exact max_le (Nat.size_le.mpr (h.1.trans_lt hl)) (Nat.size_le.mpr (h.2.trans_lt hl))

variable {m n b Λ : ℕ} {p : QVector m} {η : ℚ} {G : Graph n m} {w : List (Fin n)}
    {A : Half m Λ} {oracle : Label m → Bool} {calls : List (Call m)}
    {L : List (Numerical m)} {e : Numerical m}

theorem NumericalTrace.terminal_bits
    (h : NumericalTrace A G w p η (libraryOracles m) oracle b calls L)
    (he : e ∈ L) {q : Label m × ℚ} (hq : q ∈ e.dkvLog (libraryOracles m) oracle p η) :
    let Z := e.cfg.solve q.1 q.2
    (∀ i, Bits (terminalOutputBound b) (Z.d i)) ∧
      ∀ t, Bits (terminalOutputBound b) (Z.α t) := by
  obtain ⟨J,D,fj,fd,P,_,hs,hcoef,_⟩ := h.radii he
  have hw := h.dkv_size q (List.mem_flatMap.mpr ⟨e,he,hq⟩)
  obtain ⟨c,hc,hwork⟩ := hcoef.coeff
  have hC : Threshold.width (rational P.C) ≤ coefficientWork (levelBound b) + 1 := by
    have heq : rational P.C = c := Rat.cast_injective (α := ℝ) ((rational_eq hc).trans hc.symm)
    rw [heq]
    exact width_of_bits (hwork.bits.mono (by unfold coefficientWork; omega))
  let O := oddSet e.c.state
  let V := ↥O × Bool
  obtain ⟨i,hi⟩ := (h.original e he).1.odd
  obtain ⟨g,hg⟩ := ground_some P (⟨i,hi⟩,false)
  have hsize : size V ↥O (rational P.C) q.2 ≤ terminalInputBound b := by
    have hO : Fintype.card ↥O ≤ levelBound b := hcoef.count.symbols
    have hd := width_of_bits hw
    unfold size V terminalInputBound
    rw [Fintype.card_prod,Fintype.card_bool]
    omega
  have hle := solutionBound_poly.mono hsize
  rw [hs]
  change (∀ i, Bits _ ((SDP.Ellipsoid.solve P (signs O q.1) q.2).d i)) ∧
      ∀ t, Bits _ ((SDP.Ellipsoid.solve P (signs O q.1) q.2).α t)
  rw [SDP.Ellipsoid.solve,hg]
  obtain ⟨hd,ha⟩ := solution_bits P (signs O q.1) (SDP.Ellipsoid.oracle P (signs O q.1) g)
    (rational P.C) q.2
  exact ⟨fun i => (hd i).mono hle,fun t => (ha t).mono hle⟩

end ThinTrees.PrizeAlgorithm
