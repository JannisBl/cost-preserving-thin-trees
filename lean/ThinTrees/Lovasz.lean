module

public import ThinTrees.MoveQueries

@[expose] public section

/-! # Greedy separation for the Lovász extension

Order the coordinates of a point of the unit cube in descending order.
One pass over the prefix chain records the best queried set and the
successive increments of the objective. Submodularity bounds the sum
of these increments on every subset. Summation by parts bounds their
scalar product with the query point from below by the best prefix value
minus the value at the empty set.
-/

namespace ThinTrees.MoveSearch.Lovasz
open Finset

variable {m C : ℕ} {f : Subsets m → ℤ} {x : Fin m → ℚ}

structure Answer (m : ℕ) where
  T : Subsets m
  val : ℤ
  d : Fin m → ℤ

abbrev earlier (x : Fin m → ℚ) (i j : Fin m) := x j ≤ x i

def order (x : Fin m → ℚ) := (List.finRange m).insertionSort (earlier x)

theorem sorted (x : Fin m → ℚ) : (order x).Pairwise (earlier x) := by
  let : Std.Total (earlier x) := ⟨fun _ _ => le_total _ _⟩
  let : IsTrans (Fin m) (earlier x) := ⟨fun _ _ _ h₁ h₂ => h₂.trans h₁⟩
  exact List.pairwise_insertionSort _ _

theorem nodup (x : Fin m → ℚ) : (order x).Nodup :=
  (List.perm_insertionSort (earlier x) (List.finRange m)).nodup_iff.mpr (List.nodup_finRange m)

theorem all_indices (x : Fin m → ℚ) : (order x).toFinset = univ := by
  ext i
  simp [order,List.mem_insertionSort]

def prefixes (A : Subsets m) : List (Fin m) → List (Subsets m)
  | [] => [A]
  | i::l => A :: prefixes (insert i A) l

def combine (A : Subsets m) (a : ℤ) (i : Fin m) (b : ℤ) (q : Answer m) : Answer m where
  T := if a ≤ q.val then A else q.T
  val := min a q.val
  d j := q.d j + if i = j then b-a else 0

/-- The current prefix value is already known. Each remaining index
causes a single query at the next prefix. -/
def scan (A : Subsets m) (a : ℤ) : List (Fin m) → Plan (Subsets m) ℤ (Answer m)
  | [] => .done ⟨A,a,fun _ => 0⟩
  | i::l => .ask (insert i A) fun b =>
      (scan (insert i A) b l).bind fun q => .done (combine A a i b q)

def separate (x : Fin m → ℚ) : Plan (Subsets m) ℤ (Answer m) :=
  .ask ∅ fun a => scan ∅ a (order x)

theorem cost_scan (A : Subsets m) (a : ℤ) (l : List (Fin m)) (f : Subsets m → ℤ) :
    (scan A a l).cost f = l.length := by
  induction l generalizing A a with
  | nil => rfl
  | cons i l ih => simp only [scan,Plan.cost,Plan.cost_bind,ih,add_zero,List.length_cons]

theorem cost (x : Fin m → ℚ) (f : Subsets m → ℤ) : (separate x).cost f = m+1 := by
  simp [separate,Plan.cost,cost_scan,order]

abbrev answer (f : Subsets m → ℤ) (A : Subsets m) (l : List (Fin m)) :=
  (scan A (f A) l).run f

theorem answer_cons (A : Subsets m) (i : Fin m) (l : List (Fin m)) :
    answer f A (i::l) = combine A (f A) i (f (insert i A)) (answer f (insert i A) l) := by
  simp only [answer,scan,Plan.run,Plan.run_bind]

theorem best (A : Subsets m) (l : List (Fin m)) :
    let q := answer f A l
    q.T ∈ prefixes A l ∧ q.val = f q.T ∧ ∀ S ∈ prefixes A l, q.val ≤ f S := by
  induction l generalizing A with
  | nil => simp [answer,scan,Plan.run,prefixes]
  | cons i l ih =>
    obtain ⟨hT,hv,hs⟩ := ih (insert i A)
    simp only [answer_cons,prefixes,combine,List.mem_cons]
    refine ⟨?_,?_,?_⟩
    · split
      · exact Or.inl rfl
      · exact Or.inr hT
    · split
      · exact min_eq_left ‹_›
      · exact (min_eq_right (le_of_not_ge ‹_›)).trans hv
    · rintro S (rfl|h)
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hs S h)

theorem off_chain (A : Subsets m) (l : List (Fin m)) (j : Fin m) (hj : j ∉ l) :
    (answer f A l).d j = 0 := by
  induction l generalizing A with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨hne,hj⟩ := not_or.mp (mt List.mem_cons.mpr hj)
    simp only [answer_cons,combine,ih _ hj,ite_eq_right (Ne.symm hne),add_zero]

theorem bound (hc : ∀ S, |f S| ≤ C) (A : Subsets m) (l : List (Fin m)) (hl : l.Nodup)
    (j : Fin m) : |(answer f A l).d j| ≤ 2*(C:ℤ) := by
  induction l generalizing A with
  | nil => simp [answer,scan,Plan.run]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    simp only [answer_cons,combine]
    by_cases hij : i = j
    · subst j
      rw [off_chain _ _ _ hi,ite_eq_left rfl,zero_add,two_mul]
      exact (abs_sub _ _).trans (add_le_add (hc _) (hc _))
    · rw [ite_eq_right hij,add_zero]
      exact ih _ hl

/-- Diminishing returns, applied after each successive prefix. -/
theorem support (hs : Submodular f) (A : Subsets m) (l : List (Fin m)) (hl : l.Nodup)
    (S : Subsets m) (hS : S ⊆ l.toFinset) :
    ∑ j ∈ S, (answer f A l).d j ≤ f (A ∪ S) - f A := by
  induction l generalizing A S with
  | nil =>
    have he : S = ∅ := by simpa using hS
    simp [he]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    rw [List.toFinset_cons] at hS
    have ht : S.erase i ⊆ l.toFinset := by
      intro j hj
      obtain ⟨hne,hj⟩ := mem_erase.mp hj
      exact (mem_insert.mp (hS hj)).resolve_left hne
    have h := ih (insert i A) hl (S.erase i) ht
    simp only [answer_cons,combine,sum_add_distrib,sum_ite_eq]
    by_cases hmem : i ∈ S
    · have he : insert i A ∪ S.erase i = A ∪ S := by
        ext j
        by_cases hij : j = i <;> simp [hij,hmem]
      rw [he] at h
      rw [ite_eq_left hmem,← sum_erase_add _ _ hmem,off_chain _ _ _ hi]
      omega
    · rw [erase_eq_of_notMem hmem] at h
      have hu : insert i A ∪ (A ∪ S) = insert i A ∪ S := by
        ext j
        simp only [mem_union,mem_insert]
        tauto
      have he : insert i A ∩ (A ∪ S) = A := by
        ext j
        by_cases hij : j = i <;> simp [hij,hmem]
        exact Or.inl
      have hm := hs (insert i A) (A ∪ S)
      rw [hu,he] at hm
      rw [ite_eq_right hmem]
      omega

theorem gain (hx : ∀ i, 0 ≤ x i) (A : Subsets m) (l : List (Fin m))
    (hl : l.Pairwise (earlier x)) (r : ℚ) (hr : 0 ≤ r) (hu : ∀ j ∈ l, x j ≤ r) :
    let q := answer f A l
    ((q.val : ℚ) - f A) * r ≤ ∑ j, (q.d j : ℚ) * x j := by
  induction l generalizing A r with
  | nil => simp [answer,scan,Plan.run]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.pairwise_cons.mp hl
    let B := insert i A
    let q := answer f B l
    have ht := ih B hl (x i) (hx i) hi
    have h₁ : ((min (f A) q.val : ℤ) : ℚ) ≤ f A := by exact_mod_cast min_le_left _ _
    have h₂ : ((min (f A) q.val : ℤ) : ℚ) ≤ q.val := by exact_mod_cast min_le_right _ _
    have h₃ := mul_le_mul_of_nonpos_left (hu i List.mem_cons_self) (sub_nonpos.mpr h₁)
    have h₄ := mul_le_mul_of_nonneg_right (sub_le_sub_left h₂ (f A : ℚ)) (hx i)
    rw [answer_cons]
    change (((min (f A) q.val : ℤ) : ℚ) - f A) * r ≤
      ∑ j, ((q.d j + if i = j then f B - f A else 0 : ℤ) : ℚ) * x j
    simp only [Int.cast_add,Int.cast_ite,Int.cast_sub,Int.cast_zero,add_mul,ite_mul,
      zero_mul,sum_add_distrib,sum_ite_eq,mem_univ,ite_true]
    linarith only [h₃,h₄,ht]

theorem spec (hs : Submodular f) (hc : ∀ S, |f S| ≤ C)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    let a := (separate x).run f
    a.val = f a.T ∧ (∀ i, |a.d i| ≤ 2*(C:ℤ)) ∧
      ∀ S : Subsets m, (f a.T : ℚ) - f S ≤
        (∑ i, (a.d i : ℚ) * x i) - ∑ i ∈ S, (a.d i : ℚ) := by
  let q := answer f ∅ (order x)
  have he : q.val = f q.T := (best (f := f) ∅ (order x)).2.1
  refine ⟨he,bound hc ∅ _ (nodup x),fun S => ?_⟩
  have h := support hs ∅ _ (nodup x) S (by rw [all_indices]; exact subset_univ _)
  rw [empty_union] at h
  have h' : ∑ i ∈ S, (q.d i : ℚ) ≤ f S - (f ∅ : ℚ) := by exact_mod_cast h
  have hg := gain (f := f) (fun i => (hx i).1) ∅ _ (sorted x) 1 (by norm_num) (fun i _ => (hx i).2)
  change (f q.T : ℚ) - f S ≤ (∑ i, (q.d i : ℚ) * x i) - ∑ i ∈ S, (q.d i : ℚ)
  rw [← he]
  linarith only [h',hg]

end ThinTrees.MoveSearch.Lovasz
