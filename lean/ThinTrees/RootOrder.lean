module

public import ThinTrees.Deletion
public import ThinTrees.MidpointData

@[expose] public section

/-! # Translation between the ordered list and the program's consecutive path -/

noncomputable section
namespace ThinTrees.Active

variable {m : ℕ} {O : Finset (Fin m)}

abbrev Order (O : Finset (Fin m)) := (↥O × Bool) ≃ Fin (Fintype.card (↥O × Bool))
def embed (i : ↥O × Bool) : Ends m := (i.1.val, i.2)
def path (ord : Order O) :=
  Finset.univ.filter fun ij : (↥O × Bool) × (↥O × Bool) =>
    (ord ij.1).val + 1 = (ord ij.2).val

private theorem energy_range (x : Ends m → ℝ) (l : List (Ends m)) :
    pathEnergy x l = ∑ k ∈ Finset.range (l.length - 1),
      ((l.map x).getD k 0 - (l.map x).getD (k+1) 0)^2 := by
  induction l with
  | nil => simp [pathEnergy]
  | cons a l ih =>
    cases l with
    | nil => simp [pathEnergy]
    | cons b l =>
      rw [pathEnergy, ih]
      simp only [List.length_cons, Nat.add_sub_cancel, Finset.sum_range_succ', List.map_cons,
        List.getD_cons_succ, List.getD_cons_zero]
      rw [add_comm]

private theorem list_equiv {l : List (Ends m)} (hl : ListsPairs O l) :
    ∃ ord : Order O, l.length = Fintype.card (↥O × Bool) ∧
      ∀ i : ↥O × Bool, (ord i).val = l.idxOf (embed i) := by
  let f : (↥O × Bool) → Fin l.length :=
    fun i => ⟨l.idxOf (embed i), List.idxOf_lt_length_iff.mpr ((hl.2 _).mpr i.1.property)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j heq
      have hi : l.get (f i) = embed i := List.idxOf_get _
      have hj : l.get (f j) = embed j := List.idxOf_get _
      rw [heq, hj] at hi
      exact Prod.ext (Subtype.ext (congrArg Prod.fst hi.symm)) (congrArg (fun k : Ends m => k.2) hi.symm)
    · intro k
      refine ⟨(⟨(l.get k).1, (hl.2 _).mp (l.get_mem k)⟩, (l.get k).2), ?_⟩
      apply Fin.ext
      exact hl.1.idxOf_getElem k.val k.isLt
  let e := Equiv.ofBijective f hf
  have hlen : l.length = Fintype.card (↥O × Bool) := by
    simpa using (Fintype.card_congr e).symm
  exact ⟨e.trans (Fin.castOrderIso hlen).toEquiv, hlen, fun _ => rfl⟩

/-- Delete the inactive labels from the vertex type and preserve the exact path energy. -/
theorem order_exists {l : List (Ends m)} (hl : ListsPairs O l) :
    ∃ ord : Order O, ∀ x : Ends m → ℝ, (∑ ij ∈ path ord,
      (x (embed ij.1) - x (embed ij.2))^2) = pathEnergy x l := by
  obtain ⟨ord, hlen, hidx⟩ := list_equiv hl
  refine ⟨ord, fun x => ?_⟩
  rw [energy_range]
  refine Finset.sum_bij (fun ij _ => (ord ij.1).val) ?_ ?_ ?_ ?_
  · intro ij hij
    have heq := (Finset.mem_filter.mp hij).2
    rw [Finset.mem_range, hlen]
    omega
  · intro a ha b hb h
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    exact Prod.ext (ord.injective (Fin.ext h)) (ord.injective (Fin.ext (by omega)))
  · intro k hk
    rw [Finset.mem_range, hlen] at hk
    refine ⟨(ord.symm ⟨k, by omega⟩, ord.symm ⟨k+1, by omega⟩), ?_, ?_⟩ <;> simp [path]
  · intro ij hij
    have hget (i : ↥O × Bool) : (l.map x).getD (ord i).val 0 = x (embed i) := by
      rw [hidx]
      have hi := List.idxOf_lt_length_iff.mpr ((hl.2 (embed i)).mpr i.1.property)
      rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
      exact congrArg x (List.idxOf_get hi)
    rw [(Finset.mem_filter.mp hij).2, hget, hget]

/-- The segment up to j bounds distances ending at j from any preceding position. -/
private theorem prefix_bound (ord : Order O) {M : Matrix (↥O × Bool) (↥O × Bool) ℝ}
    (h : Midpoint.Semi M) (i j : ↥O × Bool) (hij : (ord i).val ≤ (ord j).val) :
    M i j ≤ ∑ ij ∈ path ord with (ord ij.1).val < (ord j).val, M ij.1 ij.2 := by
  induction j using WellFounded.induction (measure (fun j => (ord j).val)).wf with
  | h j ih =>
    rcases hij.eq_or_lt with he | hlt
    · rw [ord.injective (Fin.ext he), h.diag]
      exact Finset.sum_nonneg (fun _ _ => h.nn _ _)
    let k := ord.symm ⟨(ord j).val - 1, by omega⟩
    have hk : (ord k).val + 1 = (ord j).val := by simp [k]; omega
    have hkj : (ord k).val < (ord j).val := by omega
    have hprev := ih k hkj (by omega)
    let T := (path ord).filter fun ij => (ord ij.1).val < (ord k).val
    have hsub : insert (k, j) T ⊆ (path ord).filter fun ij => (ord ij.1).val < (ord j).val := by
      intro ij hij'
      rcases Finset.mem_insert.mp hij' with rfl | hm
      · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, hkj⟩
      · obtain ⟨hp, hr⟩ := Finset.mem_filter.mp hm
        exact Finset.mem_filter.mpr ⟨hp, hr.trans hkj⟩
    refine (h.tri i k j).trans (le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => h.nn _ _)))
    rw [Finset.sum_insert (by simp [T]), add_comm]
    exact add_le_add le_rfl hprev

theorem path_bound (ord : Order O) (M : Matrix (↥O × Bool) (↥O × Bool) ℝ)
    (h : Midpoint.Semi M) (i j : ↥O × Bool) :
    M i j ≤ ∑ ij ∈ path ord, M ij.1 ij.2 := by
  have aux (i j : ↥O × Bool) (hij : (ord i).val ≤ (ord j).val) :
      M i j ≤ ∑ ij ∈ path ord, M ij.1 ij.2 :=
    (prefix_bound ord h i j hij).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => h.nn _ _)
  rcases le_total (ord i).val (ord j).val with hle | hge
  · exact aux i j hle
  · rw [h.symm]; exact aux j i hge

end ThinTrees.Active
