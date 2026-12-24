module

public import ThinTrees.RuntimePSDOrder
public import ThinTrees.RuntimeEntropyCut
public import ThinTrees.TerminalSolver
public import ThinTrees.TerminalRational

@[expose] public section

/-! # Affine data of the grounded deletion SDP

An affine entry is represented by its constant and the negative of
its linear part. This is also the direction of its separating cut.
All entries are rational on rational centers. -/

namespace ThinTrees.RuntimeTerminal
open RuntimeEllipsoid Midpoint Midpoint.SDP
open Matrix SmoothedSDP.Ellipsoid
open Turing.MultiTapeTM (encRat encProd encList)

abbrev Entry := ℚ × List ℚ
abbrev encEntry := encProd encRat encVec
abbrev Block := List (List Entry)
abbrev encBlock := encList (encList encEntry)
abbrev ProgramData := List Entry × Block × List ℕ
abbrev encProgram := encProd (encList encEntry) (encProd encBlock RuntimePSD.encOrder)

def value (x : Vec) (a : Entry) : ℚ := a.1 - dot a.2 x
def matrixAt (a : Block) (x : Vec) : Mat := a.map fun row => row.map (value x)
def witness (a : Block) (v x : Vec) := dot v (mul (matrixAt a x) v)

section
variable {I : Type} [Fintype I] [DecidableEq I] (e : Fin (Fintype.card I) ≃ I)

def coefficients (f : (I → ℚ) → ℚ) : Entry := (f 0,vector e (Program.Chart.outward f))

lemma value_eq (f : (I → ℚ) → ℚ) (F : (I → ℝ) → ℝ)
    (hf : ∀ w, (f w:ℝ) = F (embed w))
    (ha : ∀ u v a b, a+b=1 → F (a • u + b • v) = a*F u + b*F v) (x : I → ℚ) :
    value (vector e x) (coefficients e f) = f x := by
  have h₀ : embed (0 : I → ℚ) = 0 := Program.Chart.cast_zero
  have he : embed (Program.Chart.outward f) = fun i => F 0 - F (Pi.single i 1) := by
    ext i
    change ((f 0 - f (Pi.single i 1) : ℚ):ℝ) = _
    have hi : embed (Pi.single i (1:ℚ)) = Pi.single i 1 := Program.Chart.cast_single i
    rw [Rat.cast_sub,hf,hf,h₀,hi]
  apply Rat.cast_injective (α := ℝ)
  simp only [value,coefficients,dot_vector,Rat.cast_sub,hf,h₀]
  have hd : ((Program.Chart.outward f ⬝ᵥ x : ℚ) : ℝ) =
      embed (Program.Chart.outward f) ⬝ᵥ embed x := by simp [dotProduct,embed]
  rw [hd,he,Program.Chart.affine_dot F ha]
  ring

end

noncomputable section
open Midpoint.SDP.Ellipsoid

variable {V E G D : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  (e : Fin (Fintype.card (K V E)) ≃ K V E) (u : V ≃ Fin (Fintype.card V))
  (P : Midpoint.Program V E G D) (σ : E → ℝ) (g : V)

abbrev Scalar (V E : Type) := E ⊕ E ⊕ SDP.Triple V

def scalar (r : Scalar V E) (x : K V E → ℚ) : ℚ :=
  match r with
  | .inl i => (SDP.Ellipsoid.answer σ x).d i
  | .inr (.inl i) => (if σ i = 1 then 1 else 0) - (SDP.Ellipsoid.answer σ x).d i
  | .inr (.inr t) => (SDP.Ellipsoid.answer σ x).α t

def rows := Finset.univ.toList.map (fun r : Scalar V E => coefficients e (scalar σ r))

def block : Block := List.ofFn fun i => List.ofFn fun j =>
  coefficients e (fun x => matrixQ P σ g x (u.symm i) (u.symm j))

def program : ProgramData := (rows e σ,block e u P σ g,Finset.univ.toList.map fun i => (u i).val)

lemma scalar_eq (r : Scalar V E) (x : K V E → ℚ) :
    value (vector e x) (coefficients e (scalar σ r)) = scalar σ r x := by
  let F : (K V E → ℝ) → ℝ := fun w => match r with
    | .inl i => (decode σ w).d i
    | .inr (.inl i) => (if σ i = 1 then 1 else 0) - (decode σ w).d i
    | .inr (.inr t) => (decode σ w).α t
  refine value_eq e _ F ?_ ?_ x
  · intro w
    rcases r with i|i|t <;> simp [scalar,F,← answer_real,RationalVariables.real,
      apply_ite (fun a : ℚ => (a:ℝ))]
  intro w z a b h
  rcases r with i|i|t
  · by_cases he : σ i = 1 <;> simp [F,decode,he]
  · by_cases he : σ i = 1 <;> simp [F,decode,he]
    linear_combination -h
  by_cases ht : Distinct t <;> simp [F,decode,ht]

omit [DecidableEq E] in
lemma ground_affine (i j : V) (w z : K V E → ℝ) (a b : ℝ) (h : a+b=1) :
    SDP.ground g (slack P σ (decode σ (a • w + b • z))) i j =
    a * SDP.ground g (slack P σ (decode σ w)) i j +
    b * SDP.ground g (slack P σ (decode σ z)) i j := by
  have hd : (decode σ (a • w + b • z)).d = a • (decode σ w).d + b • (decode σ z).d := by
    ext k
    by_cases hk : σ k = 1 <;> simp [decode,hk]
  have ht : (decode σ (a • w + b • z)).α = a • (decode σ w).α + b • (decode σ z).α := by
    ext k
    by_cases hk : Distinct k <;> simp [decode,hk]
  unfold slack
  rw [hd,ht,slack_mix σ P _ _ _ _ h]
  simp only [SDP.ground,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Pi.add_apply,Pi.smul_apply,
    Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intros
  ring

variable {c ε : ℚ} (hc : (c:ℝ) = P.C) (he : (ε:ℝ) = P.ε)
include hc he

lemma block_eq (x : K V E → ℚ) :
    matrixAt (block e u P σ g) (vector e x) = matrix u.symm (matrixQ P σ g x) := by
  simp only [matrixAt,block,matrix,vector,List.map_ofFn,Function.comp_def]
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  refine value_eq e _ (fun w => SDP.ground g (slack P σ (decode σ w)) (u.symm i) (u.symm j))
    (fun w => ?_) (ground_affine P σ g _ _) x
  exact congrArg (fun a => a (u.symm i) (u.symm j)) (matrix_cast P σ g c ε hc he w)

lemma witness_eq (v : V → ℚ) (x : K V E → ℚ) :
    witness (block e u P σ g) (vector u.symm v) (vector e x) =
      v ⬝ᵥ matrixQ P σ g x *ᵥ v := by
  rw [witness,block_eq e u P σ g hc he,mul_vector,dot_vector]

end
end ThinTrees.RuntimeTerminal
