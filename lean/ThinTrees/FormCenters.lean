module

public import ThinTrees.FormIncidence

@[expose] public section

/-! # Combining all scales to construct the matrix responses -/

noncomputable section
namespace ThinTrees.Form
open Finset Tour Filter
open scoped Classical
variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  {P : Pool T} {Q : Blocks P} {k : P.Edge → ℤ}

namespace Prices
variable (J : Finset ℤ) (S : ∀ j, Slice Q k j)

theorem removed (ht : 0 < t) (hd : Metric (d Q)) :
    ∑ j ∈ J, removedCost (S j).removed ≤
      640000000 * (gamma t : ℝ) * Real.log (2 * gamma t) * length T (d Q) / t := by
  have hdis : (↑J : Set ℤ).PairwiseDisjoint (fun j => (S j).removed) := by
    intro i _ j _ hne
    exact disjoint_left.mpr fun b hi hj =>
      hne (rad_inj (((S i).radius b hi).symm.trans ((S j).radius b hj)))
  have hh : Dyadic (d Q) (gamma t) (J.biUnion fun j => (S j).removed) := by
    constructor
    · intro b hb
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp hb
      exact (S j).good _ hj
    · intro b hb c hc he hne
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hb
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp hc
      have hij := rad_inj (((S i).radius b hi).symm.trans (he.trans ((S j).radius c hj)))
      subst j
      exact (S i).apart _ hi _ hj hne
    · intro b hb
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp hb
      exact ⟨j,(S j).radius b hj⟩
  have hsum := hh.removed (gamma_ge ht) hd T ht
  rw [sum_biUnion hdis] at hsum
  exact hsum

def labels (f : ℤ → Vertex n → Fin (quota t)) (c : Fin (quota t)) :
    Finset (Label n) := J.sigma (fun j => (S j).keep.filter (fun v => f j v = c))

theorem remaining (ht : 0 < t) (hn : 0 < n) (hQ : Test Q)
    (hd : Metric (d Q)) (hk : Bins Q k) :
    ∃ F : Fin (quota t) → Class P (totalTest Q) (eps T) (w Q),
      ∑ c, (F c).cost = ∑ j ∈ J, ((S j).keep.card : ℝ) * rad j := by
  choose f hf using fun j => color hd (rad_pos j) (quota_pos ht) (S j).sparse
  have hh (c : Fin (quota t)) :
      ∃ F : Class P (totalTest Q) (eps T) (w Q),
        F.cost = ∑ l ∈ labels J S f c, rad l.1 := by
    refine realize ht hn hd hQ hk ?_ ?_
    · intro l hl
      exact (S l.1).sub (mem_filter.mp (mem_sigma.mp hl).2).1
    · rintro ⟨i,v⟩ hi ⟨j,z⟩ hj hne he
      change i = j at he
      subst j
      exact hf i c v (mem_sigma.mp hi).2 z (mem_sigma.mp hj).2
        (fun hev => hne (by rw [hev]))
  choose F hF using hh
  refine ⟨F,?_⟩
  simp only [hF,labels,sum_sigma]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_fiberwise (S j).keep (f j) (fun _ => rad j),sum_const,nsmul_eq_mul]

theorem classes (ht : 0 < t) (hn : 0 < n) (hQ : Test Q) (hd : Metric (d Q)) :
    Nonempty (Classes P (totalTest Q) (eps T) (w Q) 640000000) := by
  obtain ⟨k,hk⟩ := bins hd
  let S := fun j => Classical.choice (slice hd ht hn hQ hk j)
  let J := (high Q).image k
  obtain ⟨F,hF⟩ := remaining J S ht hn hQ hd hk
  refine ⟨⟨quota t,(quota_eq t).le,F,?_⟩⟩
  have hs := sum_le_sum (s := J) fun j _ => (S j).bound
  have hmap : ∀ e ∈ high Q, k e ∈ J := fun e he => mem_image_of_mem _ he
  unfold bucket at hs
  rw [sum_fiberwise_of_maps_to hmap,← Finset.mul_sum,sum_add_distrib,← hF] at hs
  refine (low_cost hd).trans (add_le_add le_rfl (hs.trans ?_))
  exact mul_le_mul_of_nonneg_left (add_le_add (removed J S ht hd) le_rfl) (by positivity)

end Prices

theorem centers : Centers 640000000 := by
  intro n m t G x T P hn ht Q hQ htri
  exact Prices.classes ht hn hQ (Prices.metric hQ hn ht htri)

/-- The metric and nonmetric responses for every tested family of quotient
graphs, at all sufficiently large packing sizes, with a uniform cutoff. -/
theorem responses :
    ∀ᶠ t : ℕ in atTop, ∀ {n m : ℕ} [Nonempty (Fin n)] {G : Graph (n+1) m}
      {x : EdgeVec m} {T : Pack G x t} (P : Pool T), P.Tested → P.Responsive :=
  tested_implies_responsive (by norm_num : (0:ℝ) ≤ 640000000) centers

end ThinTrees.Form
