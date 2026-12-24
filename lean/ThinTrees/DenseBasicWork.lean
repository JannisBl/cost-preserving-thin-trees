module

public import ThinTrees.DenseBasicWidth
public import ThinTrees.OptTimeArithmetic

@[expose] public section

/-! # Arithmetic cost of the row tests between basic LP calls

The cost of testing a row depends only on the original instance size
and the common polynomial controlling the LP outputs.
-/

namespace ThinTrees.DenseLP
open Optimization Matrix

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] {f : ℕ → ℕ}

lemma width_to_bits {s : ℕ} {x : ℚ} (h : width x ≤ s) : Bits s x :=
  ⟨(Nat.size_le.mp (max_le_iff.mp h).1).le,(Nat.size_le.mp (max_le_iff.mp h).2).le⟩

def testWork (f : ℕ → ℕ) (s : ℕ) :=
  1 + s*((s+1+(f (s+s+1)+1)+1)+1) + (s+1) + 1

lemma testWork_poly (hf : Time.Poly f) : Time.Poly (testWork f) := by
  have hh := Solver.basic_poly hf
  unfold testWork
  repeat' first | exact hh | exact Time.Poly.id | exact Time.Poly.const _ |
    apply Time.Poly.mul | apply Time.Poly.add

/-- Arithmetic for the test `(A *ᵥ z) i = b i` at any stage, evaluated
as a zero test of the residual. The read operands are the input rows
and the current point. -/
theorem Solver.stage_test_work (S : Solver f) (A : Matrix I J ℚ) (b : I → ℚ) (c : J → ℚ)
    {s : ℕ} (h : Fits A b c s) (k : ℕ) (hk : k ≤ Fintype.card J) (i : I) :
    let z := S.stage A b c k
    Work (fun a => a = b i ∨ (∃ j, a = A i j) ∨ (∃ j, a = z j))
      (testWork f s) ((A *ᵥ z) i - b i) := by
  intro z
  let reads := fun a => a = b i ∨ (∃ j, a = A i j) ∨ (∃ j, a = z j)
  have hm (j : J) : Work reads (s+1+(f (s+s+1)+1)+1) (A i j * z j) :=
    (Work.read (.inr (.inl ⟨j,rfl⟩)) (width_to_bits (h.entries i j))).mul
      (Work.read (.inr (.inr ⟨j,rfl⟩)) (width_to_bits (S.stage_width A b c h k hk j)))
  have hr : Work reads (s+1) (b i) := Work.read (.inl rfl) (width_to_bits (h.bounds i))
  have hs := Work.sum Finset.univ (fun j => A i j * z j) (fun j _ => hm j)
  exact (hs.sub hr).mono (by unfold testWork; rw [Finset.card_univ]; gcongr; exact h.cols)

end ThinTrees.DenseLP
