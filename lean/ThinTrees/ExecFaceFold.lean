module

public import ThinTrees.RuntimeDeletionBins

@[expose] public section

/-! # Right-to-left scans over vertex indices

Both packing and coloring either skip a vertex or prepend a single
record. Bound the size of every accumulator by the length of the
processed prefix and a uniform bound on the attached color. -/

namespace ThinTrees.Runtime.Centers
open Turing.MultiTapeTM ComputableInPolyTime
open Deletion (encIds encPairs)

theorem prefix_size {α : Type} (e : α ↪ List Bool) {l r : List α} (h : l <+: r) :
    (encList e l).length ≤ (encList e r).length := by
  obtain ⟨t,rfl⟩ := h
  simp [length_encList]

theorem scan_time {X S A : Type} {enc : X ↪ List Bool} {e : S ↪ List Bool} {u : A ↪ List Bool}
    {p : X → S} {l : X → List ℕ} {k : S → ℕ} {step : S → List A → ℕ → List A}
    (hp : ComputableInPolyTime p enc e) (hl : ComputableInPolyTime l enc encIds)
    (hk : ComputableInPolyTime k e encUnary)
    (hs : ComputableInPolyTime (fun q : (S × List A) × ℕ => step q.1.1 q.1.2 q.2)
      (encProd (encProd e (encList u)) encUnary) (encList u))
    (he : ∀ y b i, (encList u (step y b i)).length ≤
      (encList u b).length + 2*(2*i + 1) + k y) :
    ComputableInPolyTime (fun x => (l x).foldr (fun i b => step (p x) b i) [])
      enc (encList u) := by
  have hr := (listReverse encUnary).comp hl
  have hb := unary_add' (unary_mul' (const 2) ((encoding_length encIds).comp hr))
    (unary_mul' hr.length_list' (hk.comp hp))
  simp only [List.foldr_eq_foldl_reverse]
  refine (foldlWith_spec (step := step) hp hr (const []) hs
    (fun x keys b => (encList u b).length ≤ 2*(encIds keys).length + keys.length * k (p x))
    (by simp [encIds]) ?_ hb.polyBounded ?_).1
  · intro x keys b i _ h
    apply (he _ _ _).trans
    simp only [encIds,length_encList,List.map_append,List.map_cons,List.map_nil,List.sum_append,
      List.sum_cons,List.sum_nil,encUnary_apply,List.length_replicate,List.length_append,
      List.length_cons,List.length_nil,Nat.add_mul,Nat.one_mul] at *
    omega
  intro x keys b h hh
  exact hh.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (prefix_size encUnary h))
    (Nat.mul_le_mul_right _ h.length_le))

theorem ids_sorted {d : ℕ} (B : Finset (Fin d)) :
    Deletion.Round.ids B = (B.sort (· ≤ ·)).map Fin.val := by
  have h : Deletion.Round.enum B = B.sort (· ≤ ·) := by
    apply List.SortedLT.eq_of_mem_iff
    · exact List.sortedLT_iff_pairwise.mpr ((List.pairwise_lt_finRange d).filter _)
    · exact Finset.sortedLT_sort B
    intro i
    simp
  rw [Deletion.Round.ids,h]

theorem ids_least {d : ℕ} (B : Finset (Fin d)) (h : B.Nonempty) :
    (Deletion.Round.ids B).headD 0 = (B.min' h).val := by
  rw [ids_sorted]
  have hs := Finset.sortedLT_sort B
  let x := B.min' h
  have hx : x ∈ B.sort (· ≤ ·) := by simp [x,Finset.min'_mem]
  cases hl : B.sort (· ≤ ·) with
  | nil => rw [hl] at hx; contradiction
  | cons i l =>
    have hi : i ∈ B := by simpa using (show i ∈ B.sort (· ≤ ·) by rw [hl]; simp)
    rw [hl] at hs hx
    have hle : i ≤ x := by
      rcases List.mem_cons.mp hx with rfl|hh
      · exact le_rfl
      exact ((List.pairwise_cons.mp (List.sortedLT_iff_pairwise.mp hs)).1 _ hh).le
    exact congrArg Fin.val (le_antisymm hle (Finset.min'_le B i hi))

end ThinTrees.Runtime.Centers
