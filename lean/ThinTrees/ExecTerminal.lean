module

public import ThinTrees.ExecTerminalCorrect
public import ThinTrees.ExecTerminalTime

@[expose] public section

/-! # From the explicit path and prizes to the terminal retention mask

The input contains ordinary endpoint labels and normalized rational
weights. The chart construction, deterministic separation and weak
optimization use the same sign mask, with the last position grounded.
The proof applies to every choice of signs, including those encountered
on trials where the prize test fails. -/

namespace ThinTrees.ExecTerminal
open Marginal Midpoint PrizeAlgorithm
open Runtime.Halving (form)
open Runtime.PrizeWalk (token)
open ThinTrees.Runtime (maskOf)
open Runtime.PrizeRows (normalized)

variable {m : ℕ} {O : Label m} {G D : Type} {l : List (Ends m)}
    (P : Program (↥O × Bool) ↥O G D) (b : ℕ) (p : QVector m) (j : ℕ)
    (hl : ListsPairs O l) (hs : P.RootSetup (Active.inputOrder hl))
    (he : (accuracy (1/2) j:ℝ) = P.ε) (hc : P.C = b/P.ε^20)
    (hw : ∀ i, (normalized O p i:ℝ) = P.p i)
    (h₁ : ∀ i, P.left i = (i,false)) (h₂ : ∀ i, P.right i = (i,true))

include hs he hc hw h₁ h₂

theorem represents :
    Represents P (form (b,maskOf O,l.map token,List.ofFn p,j)) := by
  refine ⟨rfl,⟨_,hw,Runtime.PrizeRows.active_eq O p⟩,
    Runtime.PrizePath.path_nodup hl,?_,he,?_,h₁,h₂⟩
  · intro t
    rw [hs.path]
    exact Runtime.PrizePath.mem_path hl t
  change (((b:ℚ) / accuracy (1/2) j ^ 20:ℚ):ℝ) = P.C
  rw [Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,he,hc]

theorem run_eq (M : DenseLP.Machine) (ho : O.Nonempty) (s : Label m) :
    retain M (form (b,maskOf O,l.map token,List.ofFn p,j)) (maskOf s) =
      maskOf (MoveSearch.retained (solver P (Active.inputOrder hl) ho) (accuracy (1/2) j) s) :=
  retain_eq M P _ ho hs (represents P b p j hl hs he hc hw h₁ h₂) s

end ThinTrees.ExecTerminal
