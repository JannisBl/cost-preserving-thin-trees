module

public import ThinTrees.CostPrimalDual

@[expose] public section

/-! # Deterministic basis completion and combining the two cut bounds -/

namespace ThinTrees.CostLP
open Marginal Finset
variable {n m : ℕ} {G : Graph n m} {z p : EdgeVec m} {I T : Label m}
  {B : Set (Label m)} {test : Label m → Bool}

/-- Scan the face-preserving tree once, with one independence query per edge. -/
def grow (test : Label m → Bool) : List (Fin m) → Label m → Label m
  | [], I => I
  | e :: es, I => grow test es (if test (insert e I) then insert e I else I)

def augment (test : Label m → Bool) (I T : Label m) :=
  grow test (T.sort (· ≤ ·)) I

theorem grow_spec (ht : ∀ A, test A = true ↔ A ∈ independentSets B)
    (hi : I ∈ independentSets B) (l : List (Fin m)) :
    let U := grow test l I
    I ⊆ U ∧ U ⊆ I ∪ l.toFinset ∧ U ∈ independentSets B ∧
      ∀ e ∈ l, insert e U ∈ independentSets B → e ∈ U := by
  induction l generalizing I with
  | nil => exact ⟨Subset.refl _,subset_union_left,hi,by simp⟩
  | cons e l ih =>
    simp only [grow,List.toFinset_cons,List.mem_cons]
    split
    · rename_i he
      obtain ⟨hsub,hup,hu,hmax⟩ := ih ((ht _).mp he)
      refine ⟨(subset_insert _ _).trans hsub,hup.trans ?_,hu,fun i hii hh => ?_⟩
      · intro i h
        simp only [mem_union,mem_insert] at h ⊢
        tauto
      · rcases hii with rfl|hii
        · exact hsub (mem_insert_self _ _)
        · exact hmax i hii hh
    · rename_i he
      obtain ⟨hsub,hup,hu,hmax⟩ := ih hi
      refine ⟨hsub,hup.trans (union_subset_union (Subset.refl _) (subset_insert _ _)),hu,
        fun i hii hh => ?_⟩
      rcases hii with rfl|hii
      · obtain ⟨A,hA,hA'⟩ := hh
        exact False.elim (he ((ht _).mpr ⟨A,hA,(insert_subset_insert _ hsub).trans hA'⟩))
      · exact hmax i hii hh

theorem augment_spec (hex : HasExchange B) (ht : ∀ A, test A = true ↔ A ∈ independentSets B)
    (hi : I ∈ independentSets B) (hb : T ∈ B) :
    augment test I T ∈ B ∧ I ⊆ augment test I T ∧ augment test I T ⊆ I ∪ T := by
  have hh := grow_spec ht hi (T.sort (· ≤ ·))
  simp only [sort_toFinset,mem_sort] at hh
  obtain ⟨hsub,hup,hu,hmax⟩ := hh
  refine ⟨?_,hsub,hup⟩
  let U := augment test I T
  obtain ⟨A,hA,hua,hau⟩ := complete_inside_union B hex U T hu hb
  have he : A = U := by
    refine Subset.antisymm ?_ hua
    intro e he
    rcases mem_union.mp (hau he) with h|h
    · exact h
    exact hmax e h ⟨A,hA,insert_subset he hua⟩
  change U ∈ B
  exact he ▸ hA

theorem augmented {Cf Cp : ℝ}
    (ht : ∀ A, test A = true ↔ A ∈ independentSets (G.faceBases z))
    (hT : T ∈ G.faceBases z) (hI : I ∈ independentSets (G.faceBases z))
    (hp : ∀ e, 0 ≤ p e) (hcost : cost p z ≤ 2 * cost p (incidence I))
    (hface : G.Thin Cf z T) (hprize : G.Thin Cp z I) :
    let U := augment test I T
    U ∈ G.faceBases z ∧ cost p z ≤ 2 * cost p (incidence U) ∧ G.Thin (Cf + Cp) z U := by
  obtain ⟨hu,hi,hs⟩ := augment_spec (G.face_exchange z) ht hI hT
  let U := augment test I T
  refine ⟨hu,hcost.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)),fun s h => ?_⟩
  · refine sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (hp e)
    change incidence I e ≤ incidence U e
    by_cases he : e ∈ I
    · simp [incidence,he,show e ∈ U from hi he]
    by_cases h' : e ∈ U <;> simp [incidence,he,h']
  · have hc (e : Fin m) : incidence U e ≤ incidence I e + incidence T e := by
      by_cases he : e ∈ U
      · rcases mem_union.mp (hs he) with hI'|hT'
        · by_cases hT' : e ∈ T <;> norm_num [incidence,he,hI',hT']
        · by_cases hI' : e ∈ I <;> norm_num [incidence,he,hI',hT']
      by_cases hi : e ∈ I <;> by_cases ht : e ∈ T <;> norm_num [incidence,he,hi,ht]
    have ha := sum_le_sum (s := G.cut s) fun e _ => hc e
    rw [sum_add_distrib] at ha
    change ∑ e ∈ G.cut s, incidence U e ≤ _
    linarith only [ha,hface s h,hprize s h]

end ThinTrees.CostLP
