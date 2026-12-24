module

public import ThinTrees.TerminalBall
public import ThinTrees.TerminalObjective

@[expose] public section

/-! # Query count and rational widths for the grounded ellipsoid

The polynomial bounds count the centers inspected by the scan and bound
all center and shape entries, including the initial candidate. These bounds
are independent of the implementation of the separation oracle.
-/

noncomputable section
namespace ThinTrees.Midpoint.SDP.Ellipsoid
open Optimization SmoothedSDP.Ellipsoid

/-- The number of vertices and labels and the input widths needed to
choose the two radii. -/
def size (V E : Type) [Fintype V] [Fintype E] (c δ : ℚ) :=
  Fintype.card V + Fintype.card E + Threshold.width c + Threshold.width δ

def dimensionBound (s : ℕ) := s + s * (s * s)
def exponentBound (s : ℕ) := 256 + 6 * s + dimensionBound s + s + s
def queryBound (s : ℕ) := steps (dimensionBound s) (exponentBound s) + 1
def stateBound (s : ℕ) := stateBits (dimensionBound s) (exponentBound s)
def solutionBound (s : ℕ) := stateBound s + (102 + 6 * s)

theorem dimensionBound_poly : Time.Poly dimensionBound :=
  .add .id (.mul .id (.mul .id .id))

theorem exponentBound_poly : Time.Poly exponentBound :=
  .add (.add (.add (.add (.const 256) (.mul (.const 6) .id)) dimensionBound_poly) .id) .id

theorem queryBound_poly : Time.Poly queryBound := by
  unfold queryBound steps periods height
  repeat' first | exact dimensionBound_poly | exact exponentBound_poly |
    exact Time.Poly.const _ | apply Time.Poly.add | apply Time.Poly.mul

theorem stateBound_poly : Time.Poly stateBound := by
  unfold stateBound stateBits SmoothedSDP.Ellipsoid.precision steps periods height
  repeat' first | exact dimensionBound_poly | exact exponentBound_poly |
    exact Time.Poly.const _ | apply Time.Poly.add | apply Time.Poly.mul

theorem solutionBound_poly : Time.Poly solutionBound :=
  stateBound_poly.add (.add (.const 102) (.mul (.const 6) .id))

variable {V E G D : Type} [Fintype V] [Fintype E]

theorem dimension_le (V E : Type) [Fintype V] [Fintype E] (c δ : ℚ) :
    Fintype.card (K V E) ≤ dimensionBound (size V E c δ) := by
  simp only [K,Triple,Fintype.card_sum,Fintype.card_prod,dimensionBound]
  gcongr <;> unfold size <;> omega

theorem exponent_le (V E : Type) [Fintype V] [Fintype E] (c δ : ℚ) :
    exponent V E c δ ≤ exponentBound (size V E c δ) := by
  have hd := dimension_le V E c δ
  unfold exponent exponentBound
  gcongr <;> unfold size <;> omega

theorem query_le (V E : Type) [Fintype V] [Fintype E] (c δ : ℚ) :
    steps (Fintype.card (K V E)) (exponent V E c δ) + 1 ≤ queryBound (size V E c δ) := by
  have hd := dimension_le V E c δ
  have hb := exponent_le V E c δ
  unfold queryBound steps periods height
  gcongr

theorem state_le (V E : Type) [Fintype V] [Fintype E] (c δ : ℚ) :
    stateBits (Fintype.card (K V E)) (exponent V E c δ) ≤ stateBound (size V E c δ) := by
  have hd := dimension_le V E c δ
  have hb := exponent_le V E c δ
  unfold stateBound stateBits SmoothedSDP.Ellipsoid.precision steps periods height
  gcongr

private theorem raw_width (q : ℚ) : Threshold.width q ≤ SmoothedSDP.ratBinarySize q := by
  unfold Threshold.width SmoothedSDP.ratBinarySize
  omega

private theorem bits_width {q : ℚ} {s : ℕ} (h : Bits s q) : Threshold.width q ≤ s + 1 := by
  have hp := Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self s)
  exact max_le (Nat.size_le.mpr (h.1.trans_lt hp)) (Nat.size_le.mpr (h.2.trans_lt hp))

section General
variable {I : Type} [Fintype I] (o : Threshold.Oracle I) (p : I → ℚ)

private theorem best_mem (y : I → ℚ) (xs : List (I → ℚ)) :
    best o p y xs = y ∨ best o p y xs ∈ xs := by
  induction xs with
  | nil => exact .inl rfl
  | cons x xs ih =>
    simp only [best]
    split
    · exact .inr List.mem_cons_self
    · exact ih.imp_right (List.mem_cons_of_mem _)

variable [DecidableEq I]

/-- A scan returns an actual queried center or its original candidate.
It takes no new linear combinations of the accepted centers. -/
theorem minimize_width (B : ℕ) (y : I → ℚ) {s : ℕ} (hy : ∀ j, Threshold.width (y j) ≤ s)
    (j : I) : Threshold.width (minimize o p B y j) ≤ max s (stateBits (Fintype.card I) B) := by
  unfold minimize
  rcases best_mem o p y (List.ofFn (queries B (direction o p))) with he | hm
  · rw [he]
    exact (hy j).trans (le_max_left _ _)
  · obtain ⟨i,hi⟩ := List.mem_ofFn.mp hm
    rw [← hi]
    have hs := (Threshold.state_width (fun x => some (direction o p x)) B i).1 j
    exact ((raw_width _).trans hs).trans (le_max_right _ _)

end General

variable [DecidableEq V] [DecidableEq E]

theorem query_count (o : Threshold.Oracle (K V E)) (p : K V E → ℚ) (c δ : ℚ) :
    (List.ofFn (queries (exponent V E c δ) (direction o p))).length ≤
      queryBound (size V E c δ) := by
  rw [List.length_ofFn]
  exact query_le V E c δ

/-- Width of every displayed coordinate and matrix entry at every call. -/
theorem query_width (o : Threshold.Oracle (K V E)) (p : K V E → ℚ) (c δ : ℚ)
    (i : Fin (steps (Fintype.card (K V E)) (exponent V E c δ) + 1)) :
    let v := run (exponent V E c δ) (direction o p) i.val
    (∀ j, Threshold.width (v.z j) ≤ stateBound (size V E c δ)) ∧
      ∀ j k, Threshold.width (v.A j k) ≤ stateBound (size V E c δ) := by
  obtain ⟨hz,ha⟩ := Threshold.state_width (fun x => some (direction o p x)) (exponent V E c δ) i
  exact ⟨fun j => (raw_width _).trans ((hz j).trans (state_le V E c δ)),
    fun j k => (raw_width _).trans ((ha j k).trans (state_le V E c δ))⟩

theorem minimize_bound (o : Threshold.Oracle (K V E)) (p y : K V E → ℚ)
    (c δ : ℚ) {s : ℕ} (hy : ∀ j, Threshold.width (y j) ≤ s) (j : K V E) :
    Threshold.width (minimize o p (exponent V E c δ) y j) ≤
      max s (stateBound (size V E c δ)) :=
  (minimize_width o p _ y hy j).trans (max_le_max_left _ (state_le V E c δ))

omit [Fintype E] [DecidableEq E] in
theorem start_width (σ : E → ℝ) (j : K V E) :
    Threshold.width (start σ j) ≤ 102 + 6 * Fintype.card V := by
  let n := Fintype.card V
  have hn (k : ℕ) : Bits ((k+1)*n) ((n:ℚ)^(k+1)) := by
    induction k with
    | zero => simpa using Bits.natural n
    | succ k ih =>
      rw [pow_succ,Nat.succ_mul]
      exact ih.mul (Bits.natural n)
  have hi : Bits (101 + 6*n) (1 / (100 * (n:ℚ)^6)) :=
    ((by unfold Bits; decide : Bits 1 1).div
      ((by unfold Bits; decide : Bits 100 100).mul (hn 5))).mono (by omega)
  have hz : Threshold.width 0 ≤ 102 + 6*n := (by decide : Threshold.width 0 ≤ 1).trans (by omega)
  rcases j with e|t <;> simp only [start,rationalCenter]
  · split
    · have hq := (by unfold Bits; decide : Bits 3 3).div (by unfold Bits; decide : Bits 4 4)
      exact (bits_width hq).trans (by omega)
    · exact hz
  · split
    · exact (bits_width hi).trans (by unfold n; omega)
    · exact hz

theorem solution_width (P : Program V E G D) (σ : E → ℝ)
    (o : Threshold.Oracle (K V E)) (c δ : ℚ) :
    let Z := solution P σ o (exponent V E c δ)
    (∀ e, Threshold.width (Z.d e) ≤ solutionBound (size V E c δ)) ∧
      ∀ t, Threshold.width (Z.α t) ≤ solutionBound (size V E c δ) := by
  have hz : Threshold.width 0 ≤ solutionBound (size V E c δ) :=
    (by decide : Threshold.width 0 ≤ 1).trans (by unfold solutionBound; omega)
  have hw (j : K V E) : Threshold.width
      (minimize o (prices P σ) (exponent V E c δ) (start σ) j) ≤ solutionBound (size V E c δ) := by
    refine (minimize_bound o (prices P σ) (start σ) c δ (start_width σ) j).trans ?_
    unfold solutionBound
    have h : Fintype.card V ≤ size V E c δ := by unfold size; omega
    omega
  simp only [solution,answer]
  constructor <;> intro i <;> split
  · exact hw (.inl i)
  · exact hz
  · exact hw (.inr i)
  · exact hz

theorem solution_bits (P : Program V E G D) (σ : E → ℝ)
    (o : Threshold.Oracle (K V E)) (c δ : ℚ) :
    let Z := solution P σ o (exponent V E c δ)
    (∀ e, Bits (solutionBound (size V E c δ)) (Z.d e)) ∧
      ∀ t, Bits (solutionBound (size V E c δ)) (Z.α t) := by
  obtain ⟨hd,ha⟩ := solution_width P σ o c δ
  exact ⟨fun e => (Threshold.width_bits _).mono (hd e),fun t => (Threshold.width_bits _).mono (ha t)⟩

end ThinTrees.Midpoint.SDP.Ellipsoid
