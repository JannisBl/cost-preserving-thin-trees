module

public import OAI.Analysis.MatrixSigning.Model

@[expose] public section

/-! # Rational input for OpenAI's matrix signing procedure

Embed every rational entry into the real part of a rational complex
entry. The numerator and positive denominator are those stored by Lean.
-/

namespace ThinTrees.Discrepancy.KS
open OAI.CurrentKS

variable {s d : ℕ}

def entry (q : ℚ) : RationalEntry := ⟨q.num, q.den, q.den_pos⟩

theorem entry_value (q : ℚ) : (entry q).value = q := q.num_div_den

def input (H : Fin s → Matrix (Fin d) (Fin d) ℚ) : OAI.CurrentKS.Input where
  d := d
  N := s
  entries e i j := (entry (H e i j), entry 0)

theorem input_matrix (H : Fin s → Matrix (Fin d) (Fin d) ℚ) (i : Fin s) :
    (input H).matrix i = (H i).map (fun q : ℚ => (q : ℂ)) := by
  apply Matrix.ext
  intro j k
  change toComplex (entry (H i j k), entry 0) = ((H i j k : ℚ) : ℂ)
  apply Complex.ext <;> simp [toComplex, entry_value]

end ThinTrees.Discrepancy.KS
