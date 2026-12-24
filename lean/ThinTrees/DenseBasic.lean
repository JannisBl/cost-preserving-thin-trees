module

public import ThinTrees.DenseLP

@[expose] public section

/-! # Finding an optimal basic solution with the dense LP solver

First minimize the given nonnegative cost. Keep each currently tight
row tight by adding its reverse, then minimize the next coordinate.
The scalar input to every auxiliary LP consists of original entries,
their negatives and unit-vector entries. No earlier optimum is inserted
as a new right-hand side.

Complementary slackness shows that the final tight equalities fix the
primary objective and every coordinate, so they contain a square
nonsingular subsystem.
-/

noncomputable section
namespace ThinTrees.DenseLP
open Finset Matrix

variable {I J : Type} [Fintype I] [Fintype J] {f : ℕ → ℕ}

namespace Active

variable (A : Matrix I J ℚ) (b : I → ℚ) (c : J → ℚ)

def Keeps (z : J → ℚ) (x : J → ℝ) : Prop :=
  ∀ i, obj (A i) (cast z) = (b i : ℝ) → obj (A i) x = (b i : ℝ)

omit [Fintype I] in
lemma tight (z : J → ℚ) (i : I) :
    (A *ᵥ z) i = b i ↔ obj (A i) (cast z) = (b i : ℝ) := by
  rw [← Rat.cast_inj (α := ℝ)]
  simp only [obj,cast,mulVec,dotProduct,Rat.cast_sum,Rat.cast_mul]

lemma neg_obj (x : J → ℝ) : obj (-c) x = -obj c x := by
  simp [obj,sum_neg_distrib]

lemma weighted {y : I → ℚ} (hd : ∀ j, ∑ i, y i * A i j = c j) (x : J → ℝ) :
    obj c x = ∑ i, obj (A i) x * (y i:ℝ) := by
  simp only [obj,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← hd j,Rat.cast_sum,sum_mul]
  exact sum_congr rfl fun i _ => by rw [Rat.cast_mul]; ring

lemma optimal (S : Solver f) (hf : ∃ x, Feasible A b x)
    (hn : ∀ x, Feasible A b x → ∀ j, 0 ≤ x j) (hc : ∀ j, 0 ≤ c j) :
    let z := (S.run A b (-c)).1
    Feasible A b (cast z) ∧ (∀ x, Feasible A b x → obj c (cast z) ≤ obj c x) ∧
      ∀ x, Keeps A b z x → obj c x = obj c (cast z) := by
  have hb : ∃ M, ∀ x, Feasible A b x → obj (-c) x ≤ M := by
    refine ⟨0, fun x hx => ?_⟩
    rw [neg_obj,neg_nonpos]
    exact sum_nonneg fun j _ => mul_nonneg (Rat.cast_nonneg.mpr (hc j)) (hn x hx j)
  let z := (S.run A b (-c)).1
  let y := (S.run A b (-c)).2
  obtain ⟨hz,hy,hd,he⟩ := S.spec A b (-c) hf hb
  have H (x : J → ℝ) (hx : Feasible A b x) (i : I) (_ : i ∈ univ) :
      obj (A i) x * (y i:ℝ) ≤ (b i:ℝ) * (y i:ℝ) :=
    mul_le_mul_of_nonneg_right (hx i) (Rat.cast_nonneg.mpr (hy i))
  have hw := weighted A (-c) hd
  refine ⟨hz,fun x hx => ?_,fun x hx => ?_⟩
  · rw [← neg_le_neg_iff,← neg_obj,← neg_obj,he,hw x]
    exact sum_le_sum (H x hx)
  have hs : (∑ i, obj (A i) (cast z) * (y i:ℝ)) = ∑ i, (b i:ℝ) * (y i:ℝ) :=
    (hw (cast z)).symm.trans he
  rw [← neg_inj,← neg_obj,← neg_obj,he,hw x]
  refine sum_congr rfl fun i hi => ?_
  by_cases h : (y i:ℝ) = 0
  · change obj (A i) x * (y i:ℝ) = (b i:ℝ) * (y i:ℝ)
    rw [h,mul_zero,mul_zero]
  have ht := mul_right_cancel₀ h ((sum_eq_sum_iff_of_le (H _ hz)).mp hs i hi)
  rw [hx i ht]
  rfl

def extend (z : J → ℚ) : Matrix (I ⊕ I) J ℚ :=
  Matrix.of <| Sum.elim (fun i => A i)
    (fun i => if (A *ᵥ z) i = b i then -(A i) else A i)

def right (z : J → ℚ) : I ⊕ I → ℚ :=
  Sum.elim b (fun i => if (A *ᵥ z) i = b i then -(b i) else b i)

omit [Fintype I] in
lemma extra (z : J → ℚ) (i : I) :
    extend A b z (.inr i) = if (A *ᵥ z) i = b i then -(A i) else A i := rfl

omit [Fintype I] in
lemma extended (z : J → ℚ) (x : J → ℝ) :
    Feasible (extend A b z) (right A b z) x ↔ Feasible A b x ∧ Keeps A b z x := by
  change (∀ i, obj (extend A b z i) x ≤ (right A b z i:ℝ)) ↔ _
  constructor
  · intro h
    refine ⟨fun i => h (.inl i),fun i hi => le_antisymm (h (.inl i)) ?_⟩
    simpa [extra,right,(tight A b z i).mpr hi,neg_obj] using h (.inr i)
  rintro ⟨hf,hk⟩ (i|i)
  · exact hf i
  by_cases hi : (A *ᵥ z) i = b i
  · simp [extra,right,hi,neg_obj,hk i ((tight A b z i).mp hi)]
  simpa [extra,right,hi] using (show obj (A i) x ≤ _ from hf i)

omit [Fintype I] in
lemma lifted (z : J → ℚ) (w : J → ℚ) (x : J → ℝ) (h : Keeps A b w x) :
    Keeps (extend A b z) (right A b z) w x := by
  rintro (i|i)
  · exact h i
  by_cases hi : (A *ᵥ z) i = b i <;> simpa [extra,right,hi,neg_obj] using h i

variable [DecidableEq J] (S : Solver f)

def coord (j : J) : J → ℚ := fun k => if k = j then 1 else 0

@[simp] lemma coord_obj (j : J) (x : J → ℝ) : obj (coord j) x = x j := by
  simp [obj,coord,apply_ite (fun a : ℚ => (a:ℝ)),ite_mul]

def nextPoint (z : J → ℚ) (j : J) :=
  (S.run (extend A b z) (right A b z) (-coord j)).1

lemma nextPoint_spec (z : J → ℚ) (j : J) (hz : Feasible A b (cast z))
    (hn : ∀ x, Feasible A b x → ∀ i, 0 ≤ x i) :
    let w := nextPoint A b S z j
    Feasible A b (cast w) ∧ Keeps A b z (cast w) ∧
      ∀ x, Keeps A b w x → x j = cast w j := by
  obtain ⟨hw,_,he⟩ := optimal (extend A b z) (right A b z) (coord j) S
    ⟨cast z,(extended A b z _).mpr ⟨hz,fun _ => id⟩⟩
    (fun x hx => hn x ((extended A b z _).mp hx).1)
    (by intro i; unfold coord; split <;> norm_num)
  obtain ⟨hf,hk⟩ := (extended A b z _).mp hw
  exact ⟨hf,hk,fun x hx => by simpa only [coord_obj,nextPoint] using he x (lifted A b z _ x hx)⟩

def walk : (J → ℚ) → List J → (J → ℚ)
  | z, [] => z
  | z, j::js => walk (nextPoint A b S z j) js

lemma walk_spec (z : J → ℚ) (js : List J) (hz : Feasible A b (cast z))
    (hn : ∀ x, Feasible A b x → ∀ i, 0 ≤ x i) :
    let w := walk A b S z js
    Feasible A b (cast w) ∧ Keeps A b z (cast w) ∧
      ∀ x, Keeps A b w x → ∀ j ∈ js, x j = cast w j := by
  induction js generalizing z with
  | nil => exact ⟨hz,fun _ => id,fun _ _ _ hj => by simp at hj⟩
  | cons j js ih =>
    obtain ⟨hw,hk,he⟩ := nextPoint_spec A b S z j hz hn
    obtain ⟨hf,hg,ht⟩ := ih _ hw
    refine ⟨hf,fun i hi => hg i (hk i hi),fun x hx k h => ?_⟩
    rcases List.mem_cons.mp h with rfl|h
    · exact (he x (fun i hi => hx i (hg i hi))).trans (he _ hg).symm
    exact ht x hx k h

def order (J : Type) [Fintype J] : List J := List.ofFn (Fintype.equivFin J).symm

omit [DecidableEq J] in
@[simp] lemma mem_order (j : J) : j ∈ order J :=
  List.mem_ofFn.mpr ⟨_,(Fintype.equivFin J).symm_apply_apply j⟩

omit [DecidableEq J] in
@[simp] lemma order_length : (order J).length = Fintype.card J := by simp [order]

end Active

open DenseLP.Active
namespace Solver

variable [DecidableEq J] (S : Solver f) (A : Matrix I J ℚ) (b : I → ℚ) (c : J → ℚ)

def basic : J → ℚ := walk A b S (S.run A b (-c)).1 (order J)

theorem basic_result (hf : ∃ x, Feasible A b x)
    (hn : ∀ x, Feasible A b x → ∀ j, 0 ≤ x j) (hc : ∀ j, 0 ≤ c j) :
    let z := S.basic A b c
    Feasible A b (cast z) ∧ (∀ x, Feasible A b x → obj c (cast z) ≤ obj c x) ∧
    ∀ x, Keeps A b z x → x = cast z := by
  obtain ⟨hz,hm,he⟩ := optimal A b c S hf hn hc
  obtain ⟨hw,hk,ht⟩ := walk_spec A b S _ (order J) hz hn
  exact ⟨hw,fun x hx => (he _ hk).le.trans (hm x hx),
    fun x hx => funext fun j => ht x hx j (mem_order j)⟩

theorem basic_unique (hf : ∃ x, Feasible A b x)
    (hn : ∀ x, Feasible A b x → ∀ j, 0 ≤ x j) (hc : ∀ j, 0 ≤ c j)
    (x : J → ℝ) (h : ∀ i, obj (A i) (cast (S.basic A b c)) = (b i : ℝ) →
      obj (A i) x = (b i : ℝ)) : x = cast (S.basic A b c) :=
  (S.basic_result A b c hf hn hc).2.2 x h

/-- If the tight equalities determine the point, their matrix has full
column rank. Choose a maximal independent family of its rows. -/
lemma tight_basis (z : J → ℚ) (h : ∀ x, Keeps A b z x → x = cast z) :
    ∃ sel : J → I, Function.Injective sel ∧ (A.submatrix sel id).det ≠ 0 ∧
    (A.submatrix sel id) *ᵥ z = fun j => b (sel j) := by
  classical
  let T := {i // (A *ᵥ z) i = b i}
  let B := A.submatrix (fun i : T => i.val) id
  have hi : Function.Injective B.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    refine eq_bot_iff.mpr fun x hx => ?_
    have he : B *ᵥ x = 0 := hx
    have hz : cast (z + x) = cast z := by
      refine h _ fun i hi => (tight A b _ i).mp ?_
      have ht := (tight A b z i).mpr hi
      have hzero : (A *ᵥ x) i = 0 := congrFun he ⟨i,ht⟩
      rw [mulVec_add,Pi.add_apply,hzero,add_zero,ht]
    change x = 0
    funext j
    simpa [cast] using congrFun hz j
  obtain ⟨σ,pick,hp,hs,hli⟩ := exists_linearIndependent' ℚ B.row
  let := Finite.of_injective pick hp
  let := Fintype.ofFinite σ
  let e : J ≃ σ := Fintype.equivOfCardEq <| calc
    Fintype.card J = B.rank := by
      rw [← B.finrank_range_mulVecLin,← Module.finrank_pi ℚ]
      exact (LinearEquiv.ofInjective B.mulVecLin hi).finrank_eq
    _ = Fintype.card σ := by
      rw [← B.finrank_span_range_row,← hs,linearIndependent_iff_card_eq_finrank_span.mp hli,
        Set.finrank]
  let sel := fun j => (pick (e j)).val
  have hli' : LinearIndependent ℚ (A.submatrix sel id).row := hli.comp e e.injective
  exact ⟨sel,Subtype.val_injective.comp (hp.comp e.injective),
    ((A.submatrix sel id).isUnit_iff_isUnit_det.mp
      (Matrix.mulVec_surjective_iff_isUnit.mp hli'.mulVec_surjective)).ne_zero,
    funext fun j => (pick (e j)).property⟩

theorem basic_spec (hf : ∃ x, Feasible A b x)
    (hn : ∀ x, Feasible A b x → ∀ j, 0 ≤ x j) (hc : ∀ j, 0 ≤ c j) :
    let z := S.basic A b c
    Feasible A b (cast z) ∧ (∀ x, Feasible A b x → obj c (cast z) ≤ obj c x) ∧
    ∃ sel : J → I, Function.Injective sel ∧ (A.submatrix sel id).det ≠ 0 ∧
    (A.submatrix sel id) *ᵥ z = fun j => b (sel j) := by
  obtain ⟨hf',hm,he⟩ := S.basic_result A b c hf hn hc
  exact ⟨hf',hm,tight_basis A b _ he⟩

end Solver
end ThinTrees.DenseLP
