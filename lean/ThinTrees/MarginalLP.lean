module

public import ThinTrees.MarginalSubsystem

@[expose] public section

/-! # Basic feasible solutions of the explicit marginal equations

All column labels are subsets of a finite ground set. This section works
for any finite family of such labels, independently of the thin-tree problem.
-/

namespace ThinTrees.Marginal
open Finset
variable {m n : ℕ} {x : QVector m} {S : Finset (Label m)}

theorem incidence_injective : Function.Injective (incidence (m := m)) := by
  intro T U he
  ext e
  have h := congrFun he e
  by_cases ht : e ∈ T <;> by_cases hu : e ∈ U <;> simp_all [incidence]

structure Result (m : ℕ) where
  support : Finset (Label m)
  weight : Label m → ℚ

/-- Basic feasible solution, with the zero variables omitted. -/
structure Basic (x : QVector m) (S : Finset (Label m)) (z : Result m) : Prop where
  sub : z.support ⊆ S
  positive : ∀ T ∈ z.support, 0 < z.weight T
  sum : (∑ T ∈ z.support, z.weight T) = 1
  mean : ∀ i, ∑ T ∈ z.support, (z.weight T : ℝ) * incidence T i = real x i
  basic : AffineIndependent ℝ ((↑) : ↥(z.support.image incidence) → EdgeVec m)

/-- Feasibility over the reals yields a rational basic solution of this
explicit normalization-and-incidence LP. -/
theorem basic_exists (hx : real x ∈ convexHull ℝ (incidence '' (↑S : Set (Label m)))) :
    ∃ z, Basic x S z := by
  classical
  rw [convexHull_eq_union] at hx
  simp only [exists_prop, Set.mem_iUnion] at hx
  obtain ⟨t,ht,hi,hxt⟩ := hx
  obtain ⟨w, hw, hw1, hwx⟩ := Finset.mem_convexHull'.mp hxt
  obtain ⟨v,hv⟩ := basic_solution_rational t hi (by
    intro y hy e
    obtain ⟨T, _, rfl⟩ := ht hy
    by_cases he : e ∈ T <;> simp [incidence, he]) w hw1 hwx (fun i => ⟨x i,rfl⟩)
  let U := S.filter fun T => incidence T ∈ t ∧ v (incidence T) ≠ 0
  have him : U.image incidence = t.filter (fun y => v y ≠ 0) := by
    ext y
    constructor
    · intro hy
      obtain ⟨T,hT,rfl⟩ := mem_image.mp hy
      exact mem_filter.mpr (mem_filter.mp hT).2
    intro hy
    obtain ⟨hyt,hv'⟩ := mem_filter.mp hy
    obtain ⟨T,hT,rfl⟩ := ht hyt
    exact mem_image.mpr ⟨T,mem_filter.mpr ⟨hT,hyt,hv'⟩,rfl⟩
  refine ⟨⟨U,v ∘ incidence⟩,filter_subset _ _,?_,?_,?_,?_⟩
  · intro T hT
    obtain ⟨hT',hne⟩ := (mem_filter.mp hT).2
    have hle : 0 ≤ (v (incidence T) : ℝ) := by rw [hv _ hT']; exact hw _ hT'
    exact lt_of_le_of_ne (by exact_mod_cast hle) (Ne.symm hne)
  · change ∑ T ∈ U, v (incidence T) = 1
    rw [← sum_image incidence_injective.injOn,him,sum_filter_ne_zero]
    apply Rat.cast_injective (α := ℝ)
    rw [Rat.cast_sum,Rat.cast_one,← hw1]
    exact sum_congr rfl hv
  · intro i
    have he := congrFun hwx i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at he
    change ∑ T ∈ U, (v (incidence T) : ℝ) * incidence T i = _
    rw [← sum_image (f := fun y => (v y : ℝ) * y i) incidence_injective.injOn,him]
    rw [sum_filter_of_ne]
    · exact (sum_congr rfl fun y hy => by rw [hv y hy]).trans he
    · exact fun y _ hne hz => hne (by simp [hz])
  · change AffineIndependent ℝ ((↑) : ↥(U.image incidence) → EdgeVec m)
    have hsub : (↑(U.image incidence) : Set (EdgeVec m)) ⊆ ↑t :=
      fun y hy => (mem_filter.mp (him ▸ (show y ∈ U.image incidence from hy))).1
    exact hi.comp_embedding ⟨Set.inclusion hsub,Set.inclusion_injective hsub⟩

/-- Interface to a deterministic basic LP solver on an explicit 0/1
matrix. No graph, cut family or rounding oracle is given to this solver. -/
structure BasicLP where
  solve {m : ℕ} (x : QVector m) (S : Finset (Label m)) : Result m
  correct {m : ℕ} (x : QVector m) (S : Finset (Label m)) : (∃ z, Basic x S z) →
    Basic x S (solve x S)

variable {z : Result m} {G : Graph n m} {C : ℝ}

theorem Basic.size (hb : Basic x S z) (hs : ∀ T ∈ S, incidence T ∈ G.good C (real x)) :
    z.support.card ≤ max 1 m := by
  have hne : z.support.Nonempty := by
    by_contra! he
    have hh := hb.sum
    rw [he,sum_empty] at hh
    exact zero_ne_one hh
  obtain ⟨T,hT⟩ := hne
  obtain ⟨U,hU,_,_,_⟩ := hs _ (hb.sub hT)
  have hcard : (z.support.image incidence).card = z.support.card := card_image_of_injOn incidence_injective.injOn
  rw [← hcard]
  refine card_le_of_common_sum _ hb.basic U.card ?_
  intro y hy
  obtain ⟨A,hA,rfl⟩ := mem_image.mp hy
  obtain ⟨B,hB,he,_,_⟩ := hs _ (hb.sub hA)
  rw [he,incidence_total,G.tree_card_eq hB hU]

theorem Basic.marginals (hb : Basic x S z) (hs : ∀ T ∈ S, incidence T ∈ G.good C (real x)) :
    RationalMarginals G C (real x) := by
  classical
  let f := Function.invFun (incidence (m := m))
  have he (T : Label m) : f (incidence T) = T := Function.leftInverse_invFun incidence_injective T
  refine ⟨z.support.image incidence,z.weight ∘ f,
    card_image_le.trans (hb.size hs),?_,?_,?_,?_⟩
  · intro y hy
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hy
    exact hs T (hb.sub hT)
  · intro y hy
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hy
    simpa only [Function.comp_apply,he] using hb.positive T hT
  · rw [sum_image incidence_injective.injOn]
    simpa only [Function.comp_apply,he] using hb.sum
  · intro i
    rw [sum_image incidence_injective.injOn]
    simpa only [Function.comp_apply,he] using hb.mean i

end ThinTrees.Marginal
