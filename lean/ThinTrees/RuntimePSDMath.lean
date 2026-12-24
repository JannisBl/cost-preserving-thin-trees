module

public import ThinTrees.RuntimeDetSolve
public import ThinTrees.RationalPSD

@[expose] public section

/-! # Reconstructing symmetric elimination from its positive pivots

A pivot set s prescribes zero residual on s and leaves the unknown
unchanged elsewhere. These are linear equations in the original input.
Solving them afresh recovers every current Schur entry and the entire
back substitution, without carrying rationals from one step to the next. -/

namespace ThinTrees.RuntimePSD
open Matrix Optimization.Symmetric RuntimeDet

variable {n : ℕ}
abbrev Vec (n : ℕ) := Fin n → ℚ

def system (A : Square n) (s : Finset (Fin n)) : Square n :=
  of fun i j => if i ∈ s then A i j else if j = i then 1 else 0

def clearAt (s : Finset (Fin n)) (w : Vec n) : Vec n := fun i => if i ∈ s then 0 else w i

noncomputable def back (A : Square n) (s : Finset (Fin n)) (w : Vec n) :=
  (system A s)⁻¹ *ᵥ clearAt s w

structure Stage (A : Square n) (s : Finset (Fin n)) (B : Square n) : Prop where
  regular : (system A s).det ≠ 0
  residual : ∀ w, A *ᵥ back A s w = B *ᵥ w

variable {A B : Square n} {s : Finset (Fin n)} {i : Fin n}

lemma initial (A : Square n) : Stage A ∅ A := by
  have he : system A ∅ = 1 := by ext i j; simp [system,Matrix.one_apply,eq_comm]
  constructor
  · simp [he]
  intro w
  simp [back,he,show clearAt ∅ w = w by ext; simp [clearAt]]

lemma system_apply (A : Square n) (s : Finset (Fin n)) (x : Vec n) (j : Fin n) :
    (system A s *ᵥ x) j = if j ∈ s then (A *ᵥ x) j else x j := by
  by_cases h : j ∈ s
  · simp [system,mulVec,dotProduct,h]
  simp [system,mulVec,dotProduct,h,ite_mul]

lemma Stage.unique (h : Stage A s B) (w x : Vec n) :
    x = back A s w ↔ (∀ j ∈ s, (A *ᵥ x) j = 0) ∧ ∀ j ∉ s, x j = w j := by
  have he : system A s *ᵥ back A s w = clearAt s w := by
    rw [back,mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.regular),one_mulVec]
  rw [← (mulVec_injective_of_det_ne_zero h.regular).eq_iff,he]
  constructor
  · intro hh
    exact ⟨fun j hj => by simpa [system_apply,clearAt,hj] using congrFun hh j,
      fun j hj => by simpa [system_apply,clearAt,hj] using congrFun hh j⟩
  rintro ⟨h₁,h₂⟩
  funext j
  by_cases hj : j ∈ s
  · simp [system_apply,clearAt,hj,h₁ j hj]
  simp [system_apply,clearAt,hj,h₂ j hj]

lemma Stage.regular_insert (h : Stage A s B) (hi : B i i ≠ 0) :
    (system A (insert i s)).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero,← isUnit_iff_isUnit_det,← mulVec_injective_iff_isUnit]
  suffices ∀ x : Vec n, system A (insert i s) *ᵥ x = 0 → x = 0 by
    intro x y he
    exact sub_eq_zero.mp (this (x-y) (by rw [mulVec_sub,he,sub_self]))
  intro x hx
  have hz (j) := congrFun hx j
  simp only [system_apply,Pi.zero_apply] at hz
  have ha (j) (hj : j ∈ s) : (A *ᵥ x) j = 0 := by simpa [hj] using hz j
  have hw (j) (hj : j ∉ s) (hne : j ≠ i) : x j = 0 := by simpa [hj,hne] using hz j
  have he : x = back A s (x i • basis i) := by
    apply (h.unique _ _).mpr
    refine ⟨ha,fun j hj => ?_⟩
    by_cases hji : j = i
    · simp [basis,hji]
    simp [basis,hji,hw j hj hji]
  have hv : (A *ᵥ x) i = 0 := by simpa using hz i
  conv_lhs at hv => rw [he,h.residual,mulVec_smul]
  have hxi : x i = 0 := (mul_eq_zero.mp (by simpa [basis] using hv : x i * B i i = 0)).resolve_right hi
  rw [hxi,zero_smul] at he
  simpa [back,show clearAt s 0 = (0 : Vec n) by ext; simp [clearAt]] using he

lemma Stage.lift_eq (h : Stage A s B) (hi : B i i ≠ 0) (w : Vec n) :
    back A (insert i s) w = back A s (lift B i w) := by
  have hu := (h.unique (lift B i w) _).mp rfl
  have he : system A (insert i s) *ᵥ back A s (lift B i w) = clearAt (insert i s) w := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [system_apply,clearAt,h.residual,lift,mulVec_sub,mulVec_smul,basis,hi]
    by_cases hjs : j ∈ s
    · simp [system_apply,hjs,clearAt,hu.1 _ hjs]
    simp [system_apply,hj,hjs,clearAt,hu.2 _ hjs]
    simp [lift,basis,hj]
  rw [back,← he,mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
    (h.regular_insert hi)),one_mulVec]

lemma Stage.insert_pivot (h : Stage A s B) (hb : B.IsHermitian) (hi : B i i ≠ 0) :
    Stage A (insert i s) (schur B i) := by
  refine ⟨h.regular_insert hi,fun w => ?_⟩
  have he : B.col i = B.row i := by ext j; simpa using hb.apply i j
  rw [h.lift_eq hi,h.residual,lift,mulVec_sub,mulVec_smul,basis,mulVec_single_one,he,
    schur,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.vecMulVec_mulVec]
  ext j
  simp [mulVec,div_eq_mul_inv,Matrix.row]
  ring

end ThinTrees.RuntimePSD
