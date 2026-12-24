module

public import ThinTrees.FormTaylorBits
public import ThinTrees.TimePoly

@[expose] public section

/-! # Quantitative interface between the averaged form and simultaneous signing -/

noncomputable section
namespace ThinTrees
open Filter

def SizedAuxiliary (width : ℕ → ℕ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t : ℕ in atTop, ∀ {n m : ℕ} (G : Graph (n+1) m)
    (x : EdgeVec m), x ∈ G.poly → ∀ T : Pack G x t,
    ∃ b ≤ t, (t:ℝ) - K * (t:ℝ)^(7/8:ℝ) ≤ b ∧
      ∃ (Q : Bundle T b) (L : Matrix (Fin n) (Fin n) ℝ),
        Q.q ≤ n ∧ Form.Height (width (n+t)) L ∧ Q.Controls L

end ThinTrees
