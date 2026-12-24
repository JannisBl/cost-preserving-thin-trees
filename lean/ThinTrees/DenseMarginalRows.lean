module

public import ThinTrees.DenseLP
public import ThinTrees.MarginalLP

@[expose] public section

/-! # The explicit normalization and incidence LP for the returned labels

There is one variable per distinct returned label. The normalization
row and every marginal row appear with both signs. A final block of
negative unit vectors imposes nonnegativity.
-/

noncomputable section
namespace ThinTrees.DenseLP.MarginalRows
open Finset Marginal
open scoped Classical

variable {m : ℕ} (S : Finset (Label m)) (x : QVector m)

abbrev Rows := (Option (Fin m) × Bool) ⊕ ↥S

def entry : Option (Fin m) → Label m → ℚ
  | none, _ => 1
  | some i, T => if i ∈ T then 1 else 0

def target : Option (Fin m) → ℚ
  | none => 1
  | some i => x i

def matrix : Matrix (Rows S) ↥S ℚ :=
  Matrix.of <| Sum.elim
    (fun r T => if r.2 then -entry r.1 T.val else entry r.1 T.val)
    (fun U T => if T = U then -1 else 0)

def rhs : Rows S → ℚ :=
  Sum.elim (fun r => if r.2 then -target x r.1 else target x r.1) (fun _ => 0)

def moment (v : ↥S → ℝ) (r : Option (Fin m)) :=
  ∑ T : ↥S, (entry r T.val : ℝ) * v T

theorem mass (v : ↥S → ℝ) : moment S v none = ∑ T, v T := by
  simp [moment,entry]

theorem marginal (v : ↥S → ℝ) (i : Fin m) :
    moment S v (some i) = ∑ T, v T * incidence T.val i := by
  apply sum_congr rfl
  intro T _
  by_cases h : i ∈ T.val <;> simp [entry,incidence,h]

theorem upper (v : ↥S → ℝ) (r : Option (Fin m)) :
    obj (matrix S (.inl (r,false))) v = moment S v r := by
  simp [obj,matrix,moment]

theorem lower (v : ↥S → ℝ) (r : Option (Fin m)) :
    obj (matrix S (.inl (r,true))) v = -moment S v r := by
  simp [obj,matrix,moment]

theorem sign (v : ↥S → ℝ) (T : ↥S) :
    obj (matrix S (.inr T)) v = -v T := by
  simp [obj,matrix,apply_ite (fun a : ℚ => (a:ℝ)),ite_mul]

theorem feasible (v : ↥S → ℝ) :
    Feasible (matrix S) (rhs S x) v ↔
    (∀ r, moment S v r = (target x r : ℝ)) ∧ (∀ T, 0 ≤ v T) := by
  change (∀ i, obj (matrix S i) v ≤ (rhs S x i : ℝ)) ↔ _
  constructor
  · intro h
    refine ⟨fun r => le_antisymm ?_ ?_, fun T => ?_⟩
    · simpa [upper,rhs] using h (.inl (r,false))
    · simpa [lower,rhs] using h (.inl (r,true))
    · simpa [sign,rhs] using h (.inr T)
  · rintro ⟨hr,hv⟩ (⟨r,_|_⟩|T)
    · simp [upper,hr,rhs]
    · simp [lower,hr,rhs]
    · simp [sign,rhs,hv]

variable {S x}

/-- Extend weights by zero along an inclusion of finite supports. -/
def padded {α : Type} [Zero α] (U : Finset (Label m)) (w : ↥U → α) (T : Label m) : α :=
  if h : T ∈ U then w ⟨T,h⟩ else 0

@[simp] theorem padded_val {α : Type} [Zero α] (U : Finset (Label m)) (w : ↥U → α)
    (T : ↥U) : padded U w T.val = w T := dite_eq_left T.property

theorem padded_sum {U : Finset (Label m)} (h : U ⊆ S) (w : ↥U → ℝ) (c : Label m → ℝ) :
    ∑ T : ↥S, padded U w T.val * c T.val = ∑ T : ↥U, w T * c T.val := by
  let v (T : Label m) := padded U w T * c T
  have he : ∑ T ∈ U, v T = ∑ T ∈ S, v T := by
    apply sum_subset h
    intro T _ ht
    simp [v,padded,ht]
  rw [sum_subtype U (fun _ => Iff.rfl), sum_subtype S (fun _ => Iff.rfl)] at he
  simpa only [v,padded_val] using he.symm

theorem feasible_of_basic {z : Result m} (h : Basic x S z) :
    ∃ v, Feasible (matrix S) (rhs S x) v := by
  let w : ↥z.support → ℝ := fun T => z.weight T.val
  let v : ↥S → ℝ := fun T => padded z.support w T.val
  refine ⟨v, (feasible S x v).mpr ⟨?_, ?_⟩⟩
  · rintro (_|i)
    · have he := padded_sum h.sub w (fun _ => 1)
      simp only [mul_one] at he
      rw [mass, he, target, Rat.cast_one]
      have hh := congrArg (Rat.cast : ℚ → ℝ) h.sum
      rw [Rat.cast_sum,Rat.cast_one,sum_subtype z.support (fun _ => Iff.rfl)] at hh
      exact hh
    · rw [marginal, padded_sum h.sub w (fun T => incidence T i)]
      have hh := h.mean i
      rw [sum_subtype z.support (fun _ => Iff.rfl)] at hh
      exact hh
  · intro T
    unfold v padded
    split
    · rename_i hT
      unfold w
      exact_mod_cast (h.positive _ hT).le
    · exact le_rfl

/-- Delete exactly the zero variables. The LP itself uses all columns of S. -/
def output (S : Finset (Label m)) (z : ↥S → ℚ) : Result m :=
  ⟨S.filter (fun T => padded S z T ≠ 0), padded S z⟩

private theorem direction_zero {z : ↥S → ℚ}
    (hu : ∀ v : ↥S → ℝ, (∀ i, obj (matrix S i) (cast z) = (rhs S x i : ℝ) →
      obj (matrix S i) v = (rhs S x i : ℝ)) → v = cast z)
    (d : ↥S → ℝ) (hd : ∀ r, moment S d r = 0) (hn : ∀ T, z T = 0 → d T = 0) :
    d = 0 := by
  have he : cast z + d = cast z := by
    apply hu
    rintro (⟨r,_|_⟩|T) hh
    · simp only [upper,moment,Pi.add_apply,mul_add,sum_add_distrib] at hh ⊢
      rw [hh, show ∑ T, (entry r T.val:ℝ) * d T = 0 from hd r, add_zero]
    · simp only [lower,moment,Pi.add_apply,mul_add,sum_add_distrib] at hh ⊢
      rw [show ∑ T, (entry r T.val:ℝ) * d T = 0 from hd r, add_zero, hh]
    · have hT : z T = 0 := by simpa [sign,rhs,cast] using hh
      rw [sign] at hh ⊢
      rw [Pi.add_apply,hn _ hT,add_zero,hh]
  exact add_left_cancel (he.trans (add_zero _).symm)

/-- An affine dependence would preserve every normalization and incidence
equation. Extending it by zero also preserves each tight nonnegativity row,
contradicting uniqueness on the active rows. -/
theorem independent {z : ↥S → ℚ}
    (hu : ∀ v : ↥S → ℝ, (∀ i, obj (matrix S i) (cast z) = (rhs S x i : ℝ) →
      obj (matrix S i) v = (rhs S x i : ℝ)) → v = cast z) :
    AffineIndependent ℝ ((↑) : ↥((output S z).support.image incidence) → EdgeVec m) := by
  let U := (output S z).support
  let p : ↥U → EdgeVec m := fun T => incidence T.val
  have hs : U ⊆ S := filter_subset _ _
  have hp : AffineIndependent ℝ p := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw hv T
    rw [weightedVSub_eq_linear_combination _ hw] at hv
    let d : ↥S → ℝ := fun R => padded U w R.val
    have hd (r : Option (Fin m)) : moment S d r = 0 := by
      cases r with
      | none =>
        have he := padded_sum hs w (fun _ => 1)
        simp only [mul_one] at he
        rw [mass,he,hw]
      | some i =>
        have he := congrFun hv i
        simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at he
        rw [marginal,padded_sum hs w (fun R => incidence R i)]
        exact he
    have hn (R : ↥S) (hr : z R = 0) : d R = 0 := by
      have hout : R.val ∉ U := by
        intro h
        have hh : padded S z R.val ≠ 0 := (mem_filter.mp h).2
        exact hh ((padded_val S z R).trans hr)
      simp [d,padded,hout]
    have he := congrFun (direction_zero hu d hd hn) (⟨T.val,hs T.property⟩ : ↥S)
    exact (padded_val U w T).symm.trans he
  have he : Set.range p = (↑(U.image incidence) : Set (EdgeVec m)) := by
    ext y
    simp [p,Set.mem_range]
  have hrange := hp.range
  rw [he] at hrange
  exact hrange

theorem correct {z : ↥S → ℚ} (hf : Feasible (matrix S) (rhs S x) (cast z))
    (hu : ∀ v : ↥S → ℝ, (∀ i, obj (matrix S i) (cast z) = (rhs S x i : ℝ) →
      obj (matrix S i) v = (rhs S x i : ℝ)) → v = cast z) :
    Basic x S (output S z) := by
  obtain ⟨hm,hn⟩ := (feasible S x (cast z)).mp hf
  refine ⟨filter_subset _ _,?_,?_,?_,independent hu⟩
  · intro T hT
    obtain ⟨hs,he⟩ := mem_filter.mp hT
    apply lt_of_le_of_ne _ (Ne.symm he)
    change 0 ≤ padded S z T
    rw [padded,dite_eq_left hs]
    exact Rat.cast_nonneg.mp (hn ⟨T,hs⟩)
  · change ∑ T ∈ S.filter (fun T => padded S z T ≠ 0), padded S z T = 1
    rw [sum_filter_ne_zero,sum_subtype (F := inferInstanceAs (Fintype ↥S)) S (fun _ => Iff.rfl)]
    apply Rat.cast_injective (α := ℝ)
    simp only [Rat.cast_sum,Rat.cast_one,padded_val]
    simpa [mass,cast,target] using hm none
  · intro i
    change ∑ T ∈ S.filter (fun T => padded S z T ≠ 0),
      ((padded S z T : ℚ) : ℝ) * incidence T i = _
    rw [sum_filter_of_ne, sum_subtype (F := inferInstanceAs (Fintype ↥S)) S (fun _ => Iff.rfl)]
    · simp only [padded_val]
      simpa [marginal,cast,target,real] using hm (some i)
    · exact fun T _ hne hz => hne (by simp [hz])

end ThinTrees.DenseLP.MarginalRows
