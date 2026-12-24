module

public import ThinTrees.MoveRank

@[expose] public section

/-! # Trial moves on the free odd coordinates -/

namespace ThinTrees.MoveSearch

variable {m k : ℕ} {B : Set (Subsets m)} {O R : Subsets m} {a : Fin m → ℕ}

/-- Both children feasible implies the parent is feasible, because the
parent is their average. This recovers the rank tests at internal nodes
of the existential tree proved using the maximal tight chain. -/
private theorem parent_fit {x y z : Fin m → ℕ} (hx : fits B k x) (hy : fits B k y)
    (he : ∀ e, x e + y e = 2 * z e) : fits B k z := by
  intro S
  have hs : ∑ e ∈ S, x e + ∑ e ∈ S, y e = 2 * ∑ e ∈ S, z e := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => he i
  have h₁ := hx S
  have h₂ := hy S
  omega

private theorem erase_disjoint (hd : Disjoint O R) (e : Fin m) :
    Disjoint (O.erase e) R ∧ Disjoint (O.erase e) (insert e R) := by
  have h := Finset.disjoint_of_subset_left (Finset.erase_subset e O) hd
  exact ⟨h, Finset.disjoint_insert_right.mpr ⟨Finset.notMem_erase _ _, h⟩⟩

private theorem pair_disjoint (hd : Disjoint O R) (e f : Fin m) :
    Disjoint ((O.erase e).erase f) (insert e R) ∧
    Disjoint ((O.erase e).erase f) (insert f R) :=
  ⟨(erase_disjoint (erase_disjoint hd e).2 f).1,
    (erase_disjoint (erase_disjoint hd e).1 f).2⟩

theorem tree_fit (hm : Moves (afterRounding B k a) O R) (hd : Disjoint O R) :
    fits B (2*k) (counts a R O) := by
  induction hm with
  | @done R h =>
    intro S
    simp only [counts, mark, Finset.notMem_empty, ↓reduceIte, add_zero,
      ← Finset.mul_sum, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (h S)
  | @single O R e he _ _ ih₁ ih₂ =>
    apply parent_fit (ih₁ (erase_disjoint hd e).1) (ih₂ (erase_disjoint hd e).2)
    intro i
    by_cases hie : i = e
    · subst i
      simp [counts, mark, he, Finset.disjoint_left.mp hd he]
      omega
    simp [counts, mark, hie]
    omega
  | @pair O R e f he hf hef _ _ ih₁ ih₂ =>
    apply parent_fit (ih₁ (pair_disjoint hd e f).1) (ih₂ (pair_disjoint hd e f).2)
    intro i
    by_cases hie : i = e
    · subst i
      simp [counts, mark, he, hef, Finset.disjoint_left.mp hd he]
      omega
    by_cases hif : i = f
    · subst i
      simp [counts, mark, hf, hie, Finset.disjoint_left.mp hd hf]
      omega
    simp [counts, mark, hie, hif]
    omega

/-- A diagonal pair represents a singleton. Both orders of a genuine
pair may be tested. The two child states differ only in the rounded-up set. -/
abbrev Trial (m : ℕ) := Fin m × Fin m

def rest (O : Subsets m) (t : Trial m) := (O.erase t.1).erase t.2

def left (R : Subsets m) (t : Trial m) := if t.1 = t.2 then R else insert t.1 R

def right (R : Subsets m) (t : Trial m) := insert t.2 R

def Legal (B : Set (Subsets m)) (k : ℕ) (a : Fin m → ℕ) (O R : Subsets m)
    (t : Trial m) : Prop :=
  t.1 ∈ O ∧ t.2 ∈ O ∧ fits B (2*k) (counts a (left R t) (rest O t)) ∧
    fits B (2*k) (counts a (right R t) (rest O t))

theorem exists_legal (hb : B.Nonempty) (hex : HasExchange B) (ho : O.Nonempty)
    (hd : Disjoint O R) (hv : fits B (2*k) (counts a R O)) : ∃ t, Legal B k a O R t := by
  cases legal_moves hb hex k a O R hv with
  | done => exact (Finset.not_nonempty_empty ho).elim
  | @single _ _ e he h₁ h₂ =>
    obtain ⟨hl,hr⟩ := erase_disjoint hd e
    refine ⟨(e,e), he, he, ?_, ?_⟩
    · simpa [left, rest] using tree_fit h₁ hl
    · simpa [right, rest] using tree_fit h₂ hr
  | @pair _ _ e f he hf hef h₁ h₂ =>
    obtain ⟨hl,hr⟩ := pair_disjoint hd e f
    refine ⟨(e,f), he, hf, ?_, tree_fit h₂ hr⟩
    simpa [left, rest, hef] using tree_fit h₁ hl

theorem valid_states (hd : Disjoint O R) (t : Trial m) :
    Disjoint (rest O t) (left R t) ∧ Disjoint (rest O t) (right R t) := by
  obtain ⟨hl,hr⟩ := pair_disjoint hd t.1 t.2
  refine ⟨?_,hr⟩
  unfold left
  split
  · exact (erase_disjoint (erase_disjoint hd t.1).1 t.2).1
  exact hl

theorem decrease {t : Trial m} (he : t.1 ∈ O) : (rest O t).card < O.card :=
  lt_of_le_of_lt (Finset.card_le_card (Finset.erase_subset _ _)) (Finset.card_erase_lt_of_mem he)

/-- Even before testing feasibility, neither trial can put a coordinate
above the scale. This uses parity and the original singleton rank bound. -/
private theorem coord_bound {U W : Subsets m} (hv : fits B (2*k) (counts a R O))
    (hb : B.Nonempty) (hd : Disjoint U W) (hu : U ⊆ O) (hw : W ⊆ R ∪ O) (i : Fin m) :
    counts a W U i ≤ 2*k := by
  have h := hv {i}
  obtain ⟨T,_,ht⟩ := baseRank_attained hb {i}
  have hr : baseRank B {i} ≤ 1 := by
    rw [← ht]
    exact (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
  rw [Finset.sum_singleton] at h
  have h₀ := h.trans ((Nat.mul_le_mul_left _ hr).trans_eq (Nat.mul_one _))
  by_cases hi : i ∈ W
  · have hn := Finset.disjoint_right.mp hd hi
    rcases Finset.mem_union.mp (hw hi) with hr|ho
    · simp [counts, mark, hi, hn, hr] at h₀ ⊢
      omega
    · simp [counts, mark, hi, hn, ho] at h₀ ⊢
      omega
  by_cases hi' : i ∈ U
  · simp [counts, mark, hi, hi', hu hi'] at h₀ ⊢
    omega
  simp [counts, mark, hi, hi'] at h₀ ⊢
  omega

theorem trial_bound (hv : fits B (2*k) (counts a R O)) (hb : B.Nonempty) (hd : Disjoint O R)
    {t : Trial m} (he : t.1 ∈ O) (hf : t.2 ∈ O) :
    (∀ i, counts a (left R t) (rest O t) i ≤ 2*k) ∧
    (∀ i, counts a (right R t) (rest O t) i ≤ 2*k) := by
  have hu : rest O t ⊆ O := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hR : R ⊆ R ∪ O := Finset.subset_union_left
  refine ⟨coord_bound hv hb (valid_states hd t).1 hu ?_,
    coord_bound hv hb (valid_states hd t).2 hu ?_⟩
  · unfold left
    split
    · exact hR
    exact Finset.insert_subset (Finset.mem_union_right _ he) hR
  exact Finset.insert_subset (Finset.mem_union_right _ hf) hR

end ThinTrees.MoveSearch
