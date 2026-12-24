module

public import ThinTrees.RuntimeTerminalSolution
public import ThinTrees.RuntimeCutMasks
import all Mathlib.Basic.Real.Basic

@[expose] public section

/-! # Affine dependence of the terminal SDP on the chosen signs

At a fixed chart vector, each edge contributes independently to
the grounded matrix. Empty and singleton evaluations therefore
determine every entry for an arbitrary subset of selected edges. -/

namespace ThinTrees.RuntimeRetained
open Midpoint Midpoint.SDP Midpoint.SDP.Ellipsoid RuntimeTerminal
open Marginal
open RuntimeEllipsoid (vector indicator)
open ThinTrees.Runtime (maskOf)

variable {n : ℕ}

def Split {A : Type} [AddCommGroup A] (f : Label n → A) :=
  ∀ s i, i ∉ s → f (insert i s) + f ∅ = f s + f {i}

namespace Split
variable {A : Type} [AddCommGroup A] {f h : Label n → A}

theorem fixed (x : A) : Split (fun _ : Label n => x) := fun _ _ _ => rfl

theorem one (j : Fin n) (hh : ∀ a b : Label n, (j ∈ a ↔ j ∈ b) → f a = f b) : Split f := by
  intro s i hi
  by_cases he : j = i
  · subst j
    rw [hh (insert i s) {i} (by simp),hh s ∅ (by simp [hi]),add_comm]
  rw [hh (insert i s) s (by simp [he]),hh {i} ∅ (by simp [he])]

theorem sub (hf : Split f) (hh : Split h) : Split (fun s => f s - h s) := by
  intro s i hi
  rw [sub_add_sub_comm,hf s i hi,hh s i hi,sub_add_sub_comm]

theorem sum {ι : Type} (l : Finset ι) {F : Label n → ι → A}
    (hf : ∀ i, Split fun s => F s i) : Split (fun s => ∑ i ∈ l, F s i) := by
  intro s i hi
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j _ => hf j s i hi)

theorem scale {g : Label n → ℝ} (hg : Split g) (x : ℝ) : Split (fun s => g s * x) := by
  intro s i hi
  rw [← add_mul,hg s i hi,add_mul]

theorem uncast {g : Label n → ℚ} (hg : Split (fun s => (g s : ℝ))) : Split g := by
  intro s i hi
  apply Rat.cast_injective (α := ℝ)
  rw [Rat.cast_add,Rat.cast_add]
  exact hg s i hi

end Split

def sample (f : Label n → ℚ) : Entry := (f ∅,List.ofFn fun i => f ∅ - f {i})

theorem value_sample (s : Label n) {f : Label n → ℚ} (hf : Split f) :
    value (indicator (maskOf s)) (sample f) = f s := by
  have he : f ∅ - ∑ i ∈ s, (f ∅ - f {i}) = f s := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      linarith only [ih,hf s i hi]
  have hu : indicator (maskOf s) = List.ofFn fun i => if i ∈ s then (1:ℚ) else 0 :=
    RuntimeEllipsoid.indicator_label s
  simp only [value,sample,hu,RuntimeEllipsoid.dot,RuntimeEllipsoid.zip_fn,List.map_ofFn,
    Function.comp_def,List.sum_ofFn,mul_ite,mul_one,mul_zero,← Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.univ_inter,he]

variable {O : Label n} {G D : Type}
abbrev V (O : Label n) := ↥O × Bool
abbrev Coord (O : Label n) := K (V O) ↥O
variable (R : Program (V O) ↥O G D) (g : V O)

theorem matrix_split {c ε : ℚ} (hc : (c : ℝ) = R.C) (hε : (ε : ℝ) = R.ε)
    (x : Coord O → ℚ) (i j : V O) :
    Split (fun s => matrixQ R (signs O s) g x i j) := by
  apply Split.uncast
  have h (s : Label n) : (matrixQ R (signs O s) g x i j : ℝ) =
      SDP.ground g (slack R (signs O s) (decode (signs O s) (SmoothedSDP.Ellipsoid.embed x))) i j :=
    congrArg (fun A => A i j) (matrix_cast R (signs O s) g c ε hc hε x)
  simp only [h,SDP.ground,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply Split.sum
  intro t
  apply Split.scale
  simp only [slack,primalSlack,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  refine Split.sub (Split.sub (Split.fixed _) ?_) (Split.fixed _)
  apply Split.sum
  intro a
  apply Split.one a.val
  intro s t he
  by_cases ha : a.val ∈ t <;> simp [selected,decode,signs,he,ha]

theorem scalar_split (i : Scalar (V O) ↥O) (x : Coord O → ℚ) :
    Split (fun s => scalar (signs O s) i x) := by
  rcases i with e|e|t
  · apply Split.one e.val
    intro s t he
    by_cases ha : e.val ∈ t <;> simp [scalar,answer,signs,he,ha]
  · apply Split.one e.val
    intro s t he
    by_cases ha : e.val ∈ t <;> simp [scalar,answer,signs,he,ha]
  exact Split.fixed _

end ThinTrees.RuntimeRetained
