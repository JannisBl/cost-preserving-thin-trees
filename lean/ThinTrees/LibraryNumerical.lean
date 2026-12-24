module

public import ThinTrees.ThresholdScan
public import ThinTrees.TerminalSolver

@[expose] public section

/-! Both numerical procedures for the prize algorithm. The explicit
row tests and entropy routine provide the separating direction at each
threshold query. The terminal solve uses the grounded SDP oracle. -/

noncomputable section
namespace ThinTrees.PrizeAlgorithm
open Midpoint Marginal Threshold

def verifiedSolvers (m : ℕ) : LocalSolvers m where
  check {O} {_ _} [_] [_] P U R := directions (scan P (signs O R) (free O U))
  separate P := scan_separates P
  solve {O} {_ _} P R := SDP.Ellipsoid.solve P (signs O R)
  dkv P ord hs _ hc R g := by
    obtain ⟨v,_,h⟩ := hs.terminal_setup hc ⟨g.1.val,g.1.property⟩
    exact SDP.Ellipsoid.dkv P _ g ⟨h.size,h.path_len,h.path,h.coeff,h.eps⟩ hs.normalized

def verifiedNumerical (m : ℕ) : NumericalOracles m := (verifiedSolvers m).numerical

end ThinTrees.PrizeAlgorithm
