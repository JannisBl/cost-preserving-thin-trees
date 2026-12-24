module

public import ThinTrees.SiteForestTransfer
public import ThinTrees.ForestCopies

@[expose] public section

/-! # Rank tests on the labels that have explicit copies

Keep the original set of positive labels fixed for the entire transfer
algorithm. Its intersection with the argument of a rank test preserves
submodularity. It also preserves the minimum because removing a zero
capacity label cannot increase any rank or the outside capacity.
-/

namespace ThinTrees.PackingAlgorithm.Partial.Sim
open Finset MoveSearch UnionRank Copies

variable {n m b R C q : ℕ} {G : Graph (n+1) m} {P : Subsets m} {c : Fin m → ℕ}
    {U : Family m b} (o : Optimizer m R C q)

def restricted (G : Graph (n+1) m) (P : Subsets m) (U : Family m b)
    (c : Fin m → ℕ) (S : Subsets m) := objective G U c (S ∩ P)

theorem submodular (hg : G.trees.Nonempty) : Submodular (restricted G P U c) := by
  intro S D
  have hu : (S ∪ D) ∩ P = S ∩ P ∪ D ∩ P := by ext; simp; tauto
  have hi : (S ∩ D) ∩ P = (S ∩ P) ∩ (D ∩ P) := by ext; simp
  simp only [restricted,hu,hi]
  exact objective_submodular hg _ _

theorem restricted_le (hg : G.trees.Nonempty) (hp : remaining c ⊆ P) (S : Subsets m) :
    restricted G P U c S ≤ objective G U c S := by
  rw [restricted,objective_eq hg,objective_eq hg]
  have he : outside c (S ∩ P) = outside c S := by
    apply sum_congr rfl
    intro i _
    by_cases h : 0 < c i
    · have hi := hp (mem_filter.mpr ⟨mem_univ i,h⟩)
      simp [hi]
    simp [Nat.eq_zero_of_not_pos h]
  unfold UnionRank.value
  rw [he]
  exact_mod_cast Nat.add_le_add_right
    (sum_le_sum (fun i _ => UnionRank.mono hg
      (union_subset_union (Subset.refl (U i)) (inter_subset_left (s₂ := P) (s₁ := S))))) _

theorem restricted_range (hb : b ≤ R) (hc : ∀ i, c i ≤ C) (S : Subsets m) :
    |restricted G P U c S| ≤ ((R+C)*m : ℕ) :=
  objective_range hb hc _

theorem restricted_target (hg : G.trees.Nonempty) (hb : b ≤ R) (hc : ∀ i, c i ≤ C)
    (hp : remaining c ⊆ P) :
    let f := restricted G P U c
    (f (o.plan.run f)).toNat = Partial.target o G U c := by
  let f := restricted G P U c
  have hx : Submodular f := submodular hg
  have hy : ∀ S, |f S| ≤ ((R+C)*m : ℕ) := restricted_range hb hc
  refine le_antisymm (Int.toNat_le_toNat ?_) (Int.toNat_le_toNat ?_)
  · exact (o.minimizes.correct _ hx hy _).trans (restricted_le hg hp _)
  · exact o.minimizes.correct _ (objective_submodular hg) (objective_range hb hc)
      (o.plan.run f ∩ P)

theorem push_subset (hu : ∀ i, U i ⊆ P) (i : Fin b) {e : Fin m} (he : e ∈ P) :
    ∀ j, push U i e j ⊆ P := by
  intro j
  by_cases hj : j = i
  · subst j
    rw [push,Function.update_self]
    exact insert_subset he (hu i)
  rw [push,Function.update_of_ne hj]
  exact hu j

theorem take_subset (hp : remaining c ⊆ P) (e : Fin m) : remaining (takeOne c e) ⊆ P := by
  intro i hi
  apply hp
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  have h := (mem_filter.mp hi).2
  by_cases he : i = e
  · subst i
    rw [takeOne,Function.update_self] at h
    omega
  rwa [takeOne,Function.update_of_ne he] at h

/-- The representative for every present label is its copy numbered zero. -/
def first (c : Fin m → ℕ) (I : Subsets m) : Finset (Edge c) :=
  univ.filter fun a => a.1 ∈ I ∧ a.2.val = 0

def query (c : Fin m → ℕ) (I : Subsets m) : Plan (Finset (Edge c)) Bool Bool :=
  .ask (first c I) .done

theorem first_image {I : Subsets m} (hi : I ⊆ remaining c) :
    (first c I).image Sigma.fst = I := by
  ext e
  constructor
  · intro he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    exact (mem_filter.mp ha).2.1
  · intro he
    exact mem_image.mpr ⟨⟨e,⟨0,(mem_filter.mp (hi he)).2⟩⟩,
      mem_filter.mpr ⟨mem_univ _,he,rfl⟩,rfl⟩

theorem first_inj (c : Fin m → ℕ) (I : Subsets m) :
    Set.InjOn (Sigma.fst : Edge c → Fin m) ↑(first c I) := by
  rintro ⟨e,k⟩ hk ⟨d,j⟩ hj h
  change e = d at h
  subst d
  exact congrArg (Sigma.mk e) (Fin.ext
    ((mem_filter.mp hk).2.2.trans (mem_filter.mp hj).2.2.symm))

theorem agrees {test : Finset (Edge c) → Bool}
    (h : ∀ I, test I = true ↔ Forest G I) :
    ∀ I ⊆ remaining c, (query c I).run test = CostLP.acyclic G I := by
  intro I hi
  apply Bool.eq_iff_iff.mpr
  change test (first c I) = true ↔ _
  rw [h,forest_iff,first_image hi,CostLP.acyclic_iff]
  exact and_iff_right (first_inj _ _)

end ThinTrees.PackingAlgorithm.Partial.Sim
