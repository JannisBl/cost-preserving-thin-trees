module

public import ThinTrees.FormTimeSchedule

@[expose] public section

/-! # Greedy covering and coloring at a single scale

A Boolean matrix stores the near-neighbor relation. Both routines
process a list from the tail. Packing accepts a point exactly when it
has no earlier neighbor. Coloring takes the least unused color on
the previously processed neighbors.
-/

namespace ThinTrees.Form.Prices.Center
open Tour Finset
variable {V : Type} [DecidableEq V] {d : V → V → ℝ} {a : V → V → Bool} {r : ℝ} {N : ℕ}

def neighbors (a : V → V → Bool) (B : Finset V) (x : V) := B.filter fun y => a y x

def Within (a : V → V → Bool) (d : V → V → ℝ) (r : ℝ) :=
  ∀ x y, a x y = true ↔ d x y ≤ r

def pack (a : V → V → Bool) : List V → Finset V
  | [] => ∅
  | x :: L =>
    let B := pack a L
    if (neighbors a B x).Nonempty then B else insert x B

theorem pack_spec (hd : Metric d) (ha : Within a d r) (hr : 0 ≤ r) (L : List V) :
    pack a L ⊆ L.toFinset ∧ Separated d r (pack a L) ∧
      ∀ x ∈ L, ∃ y ∈ pack a L, d x y ≤ r := by
  induction L with
  | nil => simp [pack,Separated]
  | cons x L ih =>
    obtain ⟨hs,hsep,hcov⟩ := ih
    rw [pack,List.toFinset_cons]
    dsimp only
    split
    · rename_i h
      refine ⟨hs.trans (subset_insert _ _),hsep,fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl|hy
      · obtain ⟨z,hz⟩ := h
        obtain ⟨hz,ha'⟩ := mem_filter.mp hz
        exact ⟨z,hz,(hd.symm _ _).trans_le ((ha _ _).mp ha')⟩
      exact hcov y hy
    rename_i h
    have hfar (y : V) (hy : y ∈ pack a L) : r < d y x := by
      by_contra! hh
      exact h ⟨y,mem_filter.mpr ⟨hy,(ha _ _).mpr hh⟩⟩
    refine ⟨insert_subset_insert _ hs,?_,fun y hy => ?_⟩
    · intro v hv w hw hne
      rcases mem_insert.mp hv with rfl|ham <;> rcases mem_insert.mp hw with rfl|hw
      · exact (hne rfl).elim
      · rw [hd.symm]; exact hfar _ hw
      · exact hfar _ ham
      exact hsep _ ham _ hw hne
    rcases List.mem_cons.mp hy with rfl|hy
    · exact ⟨_,mem_insert_self _ _,(hd.diag _).trans_le hr⟩
    obtain ⟨z,hz,hh⟩ := hcov _ hy
    exact ⟨z,mem_insert_of_mem hz,hh⟩

def unused (a : V → V → Bool) (B : Finset V) (x : V) (f : V → Fin N) :=
  (univ : Finset (Fin N)) \ (neighbors a B x).image f

def paint (a : V → V → Bool) (hn : 0 < N) : List V → V → Fin N
  | [] => fun _ => ⟨0,hn⟩
  | x :: L =>
    let f := paint a hn L
    let S := unused a L.toFinset x f
    Function.update f x (if h : S.Nonempty then S.min' h else ⟨0,hn⟩)

omit [DecidableEq V] in
theorem neighbors_eq (ha : Within a d (1000*r)) (B : Finset V) (x : V) :
    neighbors a B x = nearby d r B x := filter_congr fun _ _ => ha _ _

theorem paint_spec (hd : Metric d) (ha : Within a d (1000*r)) (hr : 0 < r) (hn : 0 < N)
    (L : List V) (hl : L.Nodup) (h : Sparse d r N L.toFinset) :
    ∀ i, Separated d (900*r) (L.toFinset.filter (fun x => paint a hn L x = i)) := by
  induction L with
  | nil => simp [Separated]
  | cons x L ih =>
    have hx : x ∉ L.toFinset := by simpa using (List.nodup_cons.mp hl).1
    rw [List.toFinset_cons] at h ⊢
    have hsmall : Sparse d r N L.toFinset := fun v => lt_of_le_of_lt
      (card_le_card (filter_subset_filter _ (subset_insert x _))) (h v)
    have hf := ih (List.nodup_cons.mp hl).2 hsmall
    let f := paint a hn L
    let S := unused a L.toFinset x f
    have hs : S.Nonempty := by
      have hh : ((nearby d r L.toFinset x).image f).card < (univ : Finset (Fin N)).card := by
        rw [card_univ,Fintype.card_fin]
        exact card_image_le.trans_lt (hsmall x)
      obtain ⟨i,hi,hnot⟩ := exists_mem_notMem_of_card_lt_card hh
      exact ⟨i,mem_sdiff.mpr ⟨hi,by rw [neighbors_eq ha]; exact hnot⟩⟩
    let i := S.min' hs
    have hfar (y : V) (hy : y ∈ L.toFinset) (he : f y = i) : 900*r < d y x := by
      by_contra! hle
      exact (mem_sdiff.mp (min'_mem S hs)).2 (mem_image.mpr
        ⟨y,mem_filter.mpr ⟨hy,(ha _ _).mpr (by linarith)⟩,he⟩)
    have hu : paint a hn (x::L) = Function.update f x i := by
      rw [paint]
      exact congrArg (Function.update f x) (dite_eq_left hs)
    rw [hu]
    intro j v hv w hw hvw
    obtain ⟨hv,hv'⟩ := mem_filter.mp hv
    obtain ⟨hw,hw'⟩ := mem_filter.mp hw
    have he (y : V) (hy : y ∈ L.toFinset) : Function.update f x i y = f y :=
      Function.update_of_ne (show y ≠ x from fun h' => hx (h' ▸ hy)) _ _
    rcases mem_insert.mp hv with rfl|ham <;> rcases mem_insert.mp hw with rfl|hw
    · exact False.elim (hvw rfl)
    · rw [Function.update_self] at hv'
      rw [he _ hw] at hw'
      rw [hd.symm]
      exact hfar _ hw (hw'.trans hv'.symm)
    · rw [Function.update_self] at hw'
      rw [he _ ham] at hv'
      exact hfar _ ham (hv'.trans hw'.symm)
    exact hf j _ (mem_filter.mpr ⟨ham,(he _ ham).symm.trans hv'⟩)
      _ (mem_filter.mpr ⟨hw,(he _ hw).symm.trans hw'⟩) hvw

end ThinTrees.Form.Prices.Center
