module

public import ThinTrees.SigningTimeSearch
public import ThinTrees.CostAugment

@[expose] public section

/-! # Recovering the glued bases by scanning the labels of the quotient trees

The abstract bundle has a gluing property, but carries no algorithm to select
a witness. A single greedy pass on the projected labels suffices, even when
some labels occur more than once. -/

noncomputable section
namespace ThinTrees.Bundle
open Finset PackingAlgorithm MoveSearch

variable {n m b t q r : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  (Q : Bundle T b) {test : Subsets m → Bool}

theorem scan_labels (ht : Correct (G.faceBases x) test)
    {W S : Subsets m} (hw : W ∈ G.faceBases x) (hs : W ⊆ S) :
    let A := (greedy (order S) ∅).run test
    A ∈ G.faceBases x ∧ A ⊆ S := by
  have he (l : List (Fin m)) (I : Subsets m) :
      (greedy l I).run test = CostLP.grow test l I := by
    induction l generalizing I with
    | nil => rfl
    | cons e l ih => simp only [greedy,Plan.run,CostLP.grow,ih]
  rw [he]
  have hh := CostLP.grow_spec ht (I := ∅) ⟨W,hw,empty_subset _⟩ (order S)
  simp only [order,sort_toFinset,mem_sort,empty_union] at hh
  obtain ⟨_,hup,hu,hmax⟩ := hh
  refine ⟨?_,hup⟩
  let U := CostLP.grow test (order S) ∅
  obtain ⟨A,hA,hua,hau⟩ := complete_inside_union _ (G.face_exchange x) U W hu hw
  have h : A = U := by
    refine Subset.antisymm ?_ hua
    intro e he
    rcases mem_union.mp (hau he) with h|h
    · exact h
    exact hmax e (hs h) ⟨A,hA,insert_subset he hua⟩
  change U ∈ G.faceBases x
  exact h ▸ hA

def labels (V : ∀ i, Finset (Fin (Q.ne i))) := (univ.sigma V).image Q.label

def gluePlan (V : ∀ i, Finset (Fin (Q.ne i))) := greedy (order (Q.labels V)) ∅

theorem gluePlan_calls (test : Subsets m → Bool) (V : ∀ i, Finset (Fin (Q.ne i))) :
    (Q.gluePlan V).cost test ≤ m := by
  rw [gluePlan,greedy_calls]
  simpa [order] using card_le_univ (Q.labels V)

theorem gluePlan_spec (ht : Correct (G.faceBases x) test)
    (V : ∀ i, Finset (Fin (Q.ne i))) (hv : ∀ i, V i ∈ (Q.H i).trees) :
    let U := (Q.gluePlan V).run test
    U ∈ G.faceBases x ∧ ∀ w : EdgeVec m, (∀ e, 0 ≤ w e) →
      ∑ e ∈ U, w e ≤ ∑ i, ∑ e ∈ V i, w (Q.label ⟨i,e⟩) := by
  obtain ⟨W,hw,hsub⟩ := Q.glue V hv
  have hs : W ⊆ Q.labels V := by
    intro e he
    by_contra h
    have hz (i) (f) (hf : f ∈ V i) : incidence {e} (Q.label ⟨i,f⟩) = 0 := by
      have hn : Q.label ⟨i,f⟩ ≠ e :=
        fun hh => h (mem_image.mpr ⟨⟨i,f⟩,mem_sigma.mpr ⟨mem_univ _,hf⟩,hh⟩)
      simp [incidence,hn]
    have h0 := hsub (incidence {e}) (by intro i; simp [incidence]; split <;> simp)
    rw [sum_eq_zero (fun i _ => sum_eq_zero (hz i))] at h0
    norm_num [incidence,he] at h0
  obtain ⟨hu,hus⟩ := scan_labels ht hw hs
  refine ⟨hu,fun w hw => ?_⟩
  refine (sum_le_sum_of_subset_of_nonneg hus (fun i _ _ => hw i)).trans ?_
  have hh : ∑ e ∈ Q.labels V, w e ≤ ∑ e ∈ univ.sigma V, w (Q.label e) :=
    sum_image_le_of_nonneg (fun i _ => hw i)
  rwa [sum_sigma] at hh

variable (o : Q.Solvers q) (plus : Finset Q.Edge)

def assemble (r : ℕ) (j : Fin r) := Q.gluePlan (fun i => Q.quotientTrees o plus r i j)

theorem assemble_calls (test : Subsets m → Bool) (hr : r ≤ t) :
    (∑ j, (Q.assemble o plus r j).cost test) ≤ t*m := by
  refine le_trans (sum_le_sum (g := fun _ => m) (fun j _ => Q.gluePlan_calls test _)) ?_
  simpa using Nat.mul_le_mul_right m hr

theorem assemble_spec (ht : Correct (G.faceBases x) test)
    (hv : ∀ i, Valid (Q.H i) (Q.capacity plus i) (Q.quotientTrees o plus r i)) :
    ∃ U : Pack G x r, (∀ j, (U j).val = (Q.assemble o plus r j).run test) ∧
      ∀ s, U.load s ≤ ∑ e ∈ plus, cutWeight G s (Q.label e) := by
  let V := Q.quotientTrees o plus r
  let W := fun j => (Q.assemble o plus r j).run test
  have hh (j : Fin r) := Q.gluePlan_spec ht (fun i => V i j) (fun i => (hv i).1 j)
  let U : Pack G x r := fun j => ⟨W j,(hh j).1⟩
  refine ⟨U,fun _ => rfl,fun s => ?_⟩
  let w := cutWeight G s
  have hw0 (e) : 0 ≤ w e := by simp [w,cutWeight,incidence]; split <;> norm_num
  have hw₁ (j) : mass G s (incidence (U j).val) = ∑ e ∈ W j, w e := by
    change (∑ i ∈ G.cut s, incidence (W j) i) = ∑ i ∈ W j, incidence (G.cut s) i
    rw [incidence_sum,incidence_sum,inter_comm]
  have he (i : Fin Q.q) (j : Fin r) :
      (∑ e ∈ V i j, w (Q.label ⟨i,e⟩)) =
        ∑ e, (mark (V i j) e : ℝ) * w (Q.label ⟨i,e⟩) := by simp [mark]
  rw [U.load_eq]
  simp_rw [hw₁]
  refine (sum_le_sum (fun j _ => (hh j).2 w hw0)).trans ?_
  rw [show (∑ e ∈ plus, cutWeight G s (Q.label e)) =
      ∑ e : Q.Edge, if e ∈ plus then w (Q.label e) else 0 by simp [w],
    Fintype.sum_sigma,Finset.sum_comm]
  apply sum_le_sum
  intro i _
  simp_rw [he]
  rw [sum_comm]
  apply sum_le_sum
  intro e _
  rw [← sum_mul,← Nat.cast_sum]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((hv i).2 e)) (hw0 _)).trans ?_
  simp [capacity,mark,selected,ite_mul]

end ThinTrees.Bundle
