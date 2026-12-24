module

public import ThinTrees.DenseLP

@[expose] public section

/-! # Numbering the dense LP and handling zero dimensions

The external LP theorem requires positive row and column counts.
Add a tautology and a free, zero-cost coordinate at the start. All
original coordinates follow, in the order of the finite enumeration.
-/

noncomputable section
namespace ThinTrees.DenseLP.Layout
open Fintype Finset

variable {I J X : Type} [Fintype I] [Fintype J]

abbrev Slots (I : Type) [Fintype I] := Fin (Fintype.card I + 1)

def slot (i : I) : Slots I := (Fintype.equivFin I i).succ
def pack [Zero X] (x : I → X) : Slots I → X :=
  Fin.cons 0 (fun i => x ((Fintype.equivFin I).symm i))
def read (x : Slots I → X) : I → X := fun i => x (slot i)

@[simp] lemma pack_slot [Zero X] (x : I → X) (i : I) : pack x (slot i) = x i := by
  simp [pack,slot]

@[simp] lemma pack_zero [Zero X] (x : I → X) : pack x 0 = 0 := rfl
@[simp] lemma read_pack [Zero X] (x : I → X) : read (pack x) = x := funext (pack_slot x)

lemma cases_slot {p : Slots I → Prop} (hz : p 0) (hs : ∀ i : I, p (slot i)) :
    ∀ i, p i := by
  refine Fin.cases hz fun i => ?_
  simpa [slot] using hs ((Fintype.equivFin I).symm i)

lemma pack_sum {Y : Type} [AddCommMonoid Y] (x : I → ℚ) (y : Slots I → X)
    (g : ℚ → X → Y) (h : ∀ a, g 0 a = 0) :
    ∑ i, g (pack x i) (y i) = ∑ i, g (x i) (read y i) := by
  rw [Fin.sum_univ_succ,pack_zero,h,zero_add]
  exact (((Fintype.equivFin I).sum_comp (fun i => g (pack x i.succ) (y i.succ))).symm.trans
    (sum_congr rfl fun i _ => by change g (pack x (slot i)) (read y i) = _; rw [pack_slot]))

def coeff (A : Matrix I J ℚ) : Matrix (Slots I) (Slots J) ℚ :=
  Matrix.of (pack fun i => pack (A i))

variable (A : Matrix I J ℚ) (b : I → ℚ) (c : J → ℚ)

@[simp] lemma coeff_slot (i : I) : coeff A (slot i) = pack (A i) := by
  change pack (fun k => pack (A k)) (slot i) = _
  rw [pack_slot]

@[simp] lemma coeff_zero : coeff A 0 = 0 := rfl

lemma column (j : J) : (fun i => coeff A i (slot j)) = pack (fun i => A i j) := by
  funext i
  refine cases_slot (I := I) (p := fun k => coeff A k (slot j) = pack (fun l => A l j) k)
    rfl (fun l => ?_) i
  simp

lemma feasible (x : Slots J → ℝ) :
    Feasible (coeff A) (pack b) x ↔ Feasible A b (read x) := by
  have hr (i : I) : (∑ j, (coeff A (slot i) j : ℝ)*x j) = ∑ j, (A i j : ℝ)*read x j := by
    rw [coeff_slot]
    exact pack_sum _ _ (fun a y => (a:ℝ)*y) (by simp)
  constructor
  · intro h i
    simpa only [hr,pack_slot] using h (slot i)
  intro h
  unfold Feasible
  refine cases_slot (I := I) ?_ (fun i => ?_)
  · simp
  rw [hr,pack_slot]
  exact h i

lemma value (x : Slots J → ℝ) : obj (pack c) x = obj c (read x) :=
  pack_sum _ _ (fun a y => (a:ℝ)*y) (by simp)

lemma dual (y : Slots I → ℚ)
    (h : ∀ j, ∑ i, y i * coeff A i j = pack c j) (j : J) :
    ∑ i, read y i * A i j = c j := by
  have he := h (slot j)
  rw [pack_slot] at he
  rw [← he,← pack_sum (fun i => A i j) y (fun a v => v * a) (by simp),← column]

lemma widths (s : ℕ) (ha : ∀ i j, width (A i j) ≤ s)
    (hb : ∀ i, width (b i) ≤ s) (hc : ∀ j, width (c j) ≤ s) :
    (∀ i j, width (coeff A i j) ≤ s+1) ∧
      (∀ i, width (pack b i) ≤ s+1) ∧ (∀ j, width (pack c j) ≤ s+1) := by
  have hz : width 0 ≤ s+1 := (le_refl 1).trans (Nat.succ_le_succ (Nat.zero_le s))
  have aux {K : Type} [Fintype K] {x : K → ℚ} (hx : ∀ i, width (x i) ≤ s) :
      ∀ i, width (pack x i) ≤ s+1 :=
    cases_slot (I := K) hz (fun i => by rw [pack_slot]; exact (hx i).trans (Nat.le_succ _))
  exact ⟨cases_slot (I := I) (fun _ => hz) (fun i => by rw [coeff_slot]; exact aux (ha i)),
    aux hb,aux hc⟩

end ThinTrees.DenseLP.Layout
