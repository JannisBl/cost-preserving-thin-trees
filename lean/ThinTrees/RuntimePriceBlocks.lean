module

public import ThinTrees.RuntimeProduct
public import ThinTrees.CostPrimalDual

@[expose] public section

/-! # The capped product LP as independent diagonal blocks

At a node with inherited labels D, compare against the restriction of
a common vector y. This allows each block to discard dual prices outside
its own labels, even if the optimizer chose nonzero prices for zero caps. -/

namespace ThinTrees.Runtime.Blocks
open Marginal CostLP Decomposition Finset

variable {n m : ℕ} {D : Label m} {b c z p : QVector m} {F : Formulation m}

structure Valid (F : Formulation m) (D : Label m) (b c z p : QVector m) : Prop where
  primal : F.projects (real z)
  cap : ∀ i, z i ≤ CostLP.restrict D b i
  support : ∀ i, i ∉ D → z i = 0
  sign : ∀ i, 0 ≤ p i
  dual : ∀ y, F.projects (mask D y) → cost (real c) (real z) ≤
    cost (real c) (mask D y) + cost (real p) y - cost (real p) (real b)

lemma flip_mask (D : Label m) (u v : EdgeVec m) :
    cost (mask D u) v = cost u (mask D v) := by
  apply sum_congr rfl
  intro i _
  by_cases h : i ∈ D <;> simp [mask,h]

lemma leaf {G : Graph n m} {Z : Label m} (hn : 0 < n)
    (h : Certificate (.leaf n G Z) (CostLP.restrict D b) c z p) :
    Valid (.leaf n G Z) D b c z (CostLP.restrict D p) := by
  have ht := h.primal
  rw [Formulation.projects] at ht
  have hx := (spanning_iff hn).mp ht.1
  refine ⟨h.primal,h.cap,?_,?_,?_⟩
  · intro i hi
    have hu := h.cap i
    have hl := G.nonneg hx i
    simp [CostLP.restrict,hi] at hu
    exact le_antisymm hu (by simpa [real] using hl)
  · intro i
    unfold CostLP.restrict
    split
    · exact h.sign i
    exact le_rfl
  intro y hy
  have hd := h.dual _ hy
  rw [restrict_real] at hd
  rw [restrict_real,flip_mask,flip_mask]
  exact hd

lemma twice (D A : Label m) (y : EdgeVec m) :
    mask A (mask D y) = mask (D ∩ A) y := by
  ext i
  by_cases h : i ∈ A <;> simp [mask,h]

lemma cost_add_l (z w : QVector m) (y : EdgeVec m) :
    cost (real (z+w)) y = cost (real z) y + cost (real w) y := by
  simp [cost,real,add_mul,sum_add_distrib]

lemma cost_add_r (c : EdgeVec m) (x y : EdgeVec m) :
    cost c (x+y) = cost c x + cost c y := by
  simp [cost,mul_add,sum_add_distrib]

lemma join {L R : Formulation m} {A : Label m} {w q : QVector m}
    (hl : Valid L (D ∩ A) b c z p) (hr : Valid R (D ∩ Aᶜ) b c w q) :
    Valid (.split A L R) D b c (z+w) (p+q) := by
  have hleft (i) (hi : i ∉ A) : z i = 0 := hl.support i (by simp [hi])
  have hright (i) (hi : i ∈ A) : w i = 0 := hr.support i (by simp [hi])
  refine ⟨?_,?_,?_,fun i => add_nonneg (hl.sign i) (hr.sign i),?_⟩
  · have h₁ : mask A (real (z+w)) = real z := by
      ext i
      by_cases h : i ∈ A
      · simp [mask,real,h,hright i h]
      simp [mask,real,h,hleft i h]
    have h₂ : mask Aᶜ (real (z+w)) = real w := by
      ext i
      by_cases h : i ∈ A
      · simp [mask,real,h,hright i h]
      simp [mask,real,h,hleft i h]
    rw [Formulation.projects,h₁,h₂]
    exact ⟨hl.primal,hr.primal⟩
  · intro i
    by_cases h : i ∈ A
    · simpa [CostLP.restrict,h,hright i h] using hl.cap i
    simpa [CostLP.restrict,h,hleft i h] using hr.cap i
  · intro i hi
    simp [hl.support i (by simp [hi]),hr.support i (by simp [hi])]
  intro y hy
  rw [Formulation.projects,twice,twice] at hy
  have e : real (z+w) = real z + real w := by ext i; simp [real]
  have e' : cost (real c) (mask D y) =
      cost (real c) (mask (D ∩ A) y) + cost (real c) (mask (D ∩ Aᶜ) y) := by
    rw [← twice,← twice,← cost_add_r,mask_add]
  rw [e,cost_add_r,e',cost_add_l,cost_add_l]
  linarith only [hl.dual y hy.1,hr.dual y hy.2]

lemma finish (h : Valid F univ b c z p) : Certificate F b c z p := by
  refine ⟨h.primal,fun i => by simpa [CostLP.restrict] using h.cap i,h.sign,?_⟩
  intro y hy
  have e : mask univ y = y := by ext; simp [mask]
  simpa only [e] using h.dual y (e.symm ▸ hy : F.projects (mask univ y))

end ThinTrees.Runtime.Blocks
