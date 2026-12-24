module

public import ThinTrees.SigningInterface
public import ThinTrees.SigningTimeQuery

@[expose] public section

/-! # The data passed to a single matrix signing machine

The machine receives a list of square rational matrices in row order, and
returns one bit per matrix, in the same order. A matrix of dimension zero
is the empty list. An empty family always requires the empty answer.
There is no variance bound among the inputs.

The specification on finite ordinals suffices for *every* numbering of
the edges and coordinates. The map back to the abstract signing oracle
uses a numbering only to describe which position represents each label.
-/

namespace ThinTrees.Discrepancy.SigningData
open Matrix Finset

abbrev Input := List (List (List ℚ))
abbrev Vectors := List (List ℚ)

variable {s d : ℕ}

def matrices (H : Fin s → Matrix (Fin d) (Fin d) ℚ) : Input :=
  List.ofFn fun e => List.ofFn fun i => List.ofFn fun j => H e i j

def outer (q : Vectors) : Input :=
  q.map fun v => v.map fun a => v.map fun b => a*b

def readSign (w : List Bool) (i : Fin s) : Bool := w.getD i.val false

/-- The matrix guarantee on well-formed inputs to a single list function.
The same output must satisfy the inequality for every valid variance bound. -/
def Correct (run : Input → List Bool) : Prop :=
  ∀ {s d : ℕ} (H : Fin s → Matrix (Fin d) (Fin d) ℚ),
    (∀ e, (H e).IsSymm) → (∀ e, (H e).rank ≤ 1) →
    let w := run (matrices H)
    w.length = s ∧
    ∀ σ : ℝ, 0 ≤ σ →
    (∀ y, y ⬝ᵥ (∑ e, asReal (H e) * asReal (H e)) *ᵥ y ≤ σ * (y ⬝ᵥ y)) →
    ∀ y, |y ⬝ᵥ (∑ e, (if readSign w e then (1 : ℝ) else -1) • asReal (H e)) *ᵥ y| ≤
      40 * Real.sqrt σ * (y ⬝ᵥ y)

variable {E D : Type} (u : E ≃ Fin s) (v : D ≃ Fin d)

def numbered (H : E → Matrix D D ℚ) (i : Fin s) : Matrix (Fin d) (Fin d) ℚ :=
  reindex v v (H (u.symm i))

def vectors (q : E → D → ℚ) : Vectors :=
  List.ofFn fun e => List.ofFn fun i => q (u.symm e) (v.symm i)

theorem outer_vectors (q : E → D → ℚ) :
    outer (vectors u v q) = matrices (numbered u v fun e => vecMulVec (q e) (q e)) := by
  simp only [outer, vectors, matrices, List.map_ofFn, Function.comp_def]
  rfl

variable [Fintype E] [Fintype D]

private lemma quadratic (A : E → Matrix D D ℝ) (y : Fin d → ℝ) :
    y ⬝ᵥ (∑ i, (A (u.symm i)).submatrix v.symm v.symm) *ᵥ y =
      (y ∘ v) ⬝ᵥ (∑ e, A e) *ᵥ (y ∘ v) := by
  rw [Matrix.sum_mulVec, dotProduct_sum, Matrix.sum_mulVec, dotProduct_sum,
    ← u.symm.sum_comp (fun e => (y ∘ v) ⬝ᵥ A e *ᵥ (y ∘ v))]
  exact Finset.sum_congr rfl fun i _ => by
    rw [submatrix_mulVec_equiv, Equiv.symm_symm, dotProduct_comp_equiv_symm]

variable {run : Input → List Bool}

/-- Transport both hypotheses and the quadratic form guarantee through the
given numberings. This allows the algorithm to use the order of its tables. -/
theorem Correct.forNumbering (h : Correct run) (H : E → Matrix D D ℚ)
    (hs : ∀ e, (H e).IsSymm) (hr : ∀ e, (H e).rank ≤ 1) :
    let w := run (matrices (numbered u v H))
    w.length = s ∧
    ∀ σ : ℝ, 0 ≤ σ →
    (∀ y, y ⬝ᵥ (∑ e, asReal (H e) * asReal (H e)) *ᵥ y ≤ σ * (y ⬝ᵥ y)) →
    ∀ y, |y ⬝ᵥ (∑ e, (if readSign w (u e) then (1 : ℝ) else -1) • asReal (H e)) *ᵥ y| ≤
      40 * Real.sqrt σ * (y ⬝ᵥ y) := by
  intro w
  obtain ⟨hl, hc⟩ := h (numbered u v H) (fun i => (hs _).submatrix v.symm)
    (fun i => by rw [numbered, rank_reindex]; exact hr _)
  refine ⟨hl, fun σ hσ hv y => ?_⟩
  have he (i : Fin s) : asReal (numbered u v H i) =
      (asReal (H (u.symm i))).submatrix v.symm v.symm := rfl
  have hb (z : Fin d → ℝ) : z ⬝ᵥ (∑ i, asReal (numbered u v H i) *
      asReal (numbered u v H i)) *ᵥ z ≤ σ * (z ⬝ᵥ z) := by
    simp only [he, submatrix_mul_equiv]
    rw [quadratic u v (fun e => asReal (H e) * asReal (H e))]
    simpa only [comp_equiv_dotProduct_comp_equiv] using hv (z ∘ v)
  have eq := quadratic u v (fun e =>
    (if readSign w (u e) then (1 : ℝ) else -1) • asReal (H e)) (y ∘ v.symm)
  simp only [Equiv.apply_symm_apply, submatrix_smul, Pi.smul_apply,
    Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] at eq
  rw [← eq]
  simpa only [he, comp_equiv_dotProduct_comp_equiv] using hc σ hσ hb (y ∘ v.symm)

abbrev Numbering := ∀ (A : Type) [Fintype A], A ≃ Fin (Fintype.card A)

/-- The abstract API for a specified convention for ordering each finite type. -/
def Correct.toMatrixSigning (h : Correct run) (order : Numbering) : MatrixSigning where
  run E D _ _ H e := readSign (run (matrices (numbered (order E) (order D) H))) (order E e)
  correct E D _ _ H hs hr := (h.forNumbering (order E) (order D) H hs hr).2

open scoped Classical in
noncomputable def mask (order : Numbering) (S : Finset E) : List Bool :=
  List.ofFn fun i => decide ((order E).symm i ∈ S)

/-- The full bit string agrees with the chosen positive set, including
its length. No fallback value is ever used on the outer product inputs. -/
theorem Correct.vectorSigns (h : Correct run) (order : Numbering) (q : E → D → ℚ) :
    run (outer (vectors (order E) (order D) q)) =
      mask order (((h.toMatrixSigning order).signer E D).run q) := by
  classical
  let H := fun e => vecMulVec (q e) (q e)
  have hl := (h.forNumbering (order E) (order D) H
    (fun _ => Matrix.IsSymm.ext fun _ _ => mul_comm _ _) (fun _ => rank_vecMulVec_le _ _)).1
  rw [outer_vectors, mask]
  refine List.ext_getElem (by rw [List.length_ofFn]; exact hl) fun i hi hi' => ?_
  rw [List.getElem_ofFn, Bool.eq_iff_iff, decide_eq_true_eq]
  simp only [MatrixSigning.signer, Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [Correct.toMatrixSigning,
    Equiv.apply_symm_apply, readSign]
  rw [List.getD_eq_getElem _ false hi]

end ThinTrees.Discrepancy.SigningData
