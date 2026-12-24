module

public import ThinTrees.FormTimeMarks

@[expose] public section

/-! # The numerical tests of the matching used by each class

Both directions of the equivalence include ties. Every chosen matching
in the proof passes these rational comparisons. Conversely the tests
accept only a maximizing group followed by an optimal cyclic shift.
-/

namespace ThinTrees.Form.Prices
open Finset Optimization Marked.Instance BinScan
variable {n m t b z : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  {P : Pool T} {Q : Blocks P} {R : Data P}
  {I F : Type} [Fintype I] [DecidableEq I] [DecidableEq F]
  {M : Marked.Instance I F (Vertex n)}

def largestQ (R : Data P) (b : ℕ) (u : I → Vertex n) (k : I → ℤ) (A B : Finset I) :=
  A.filter fun i => 128 * power (k i) < radiusQ R b u B i

def winningShift (R : Data P) (u v : I → Vertex n) (S B : Finset I) (g : I → I) :=
  ∃ hn : NeZero B.card, letI := hn
    ∃ (enum : Fin B.card ≃ ↥B) (pos : ↥S ↪ Fin B.card) (k : Fin B.card),
      let shift := fun (l : Fin B.card) (i : I) =>
        if hi : i ∈ S then (enum (pos ⟨i, hi⟩ + l)).val else i
      g = shift k ∧ ∀ l, ∑ i ∈ S, termQ R u v i (shift l i) ≤
        ∑ i ∈ S, termQ R u v i (g i)

def chosenQ (R : Data P) (b : ℕ) (u v : I → Vertex n) (k : I → ℤ)
    (A B S : Finset I) (g : I → I) :=
  let C := largestQ R b u k A B
  let r := radiusQ R b u B
  (C = ∅ ∧ S = ∅) ∨ ∃ i ∈ best C r, S = same C r i ∧ winningShift R u v S B g

theorem Represents.largest (h : Represents R Q b) (hM : M.d = d Q)
    {k : I → ℤ} (hk : ∀ i, M.r i = rad (k i)) (H : Groups M) (f : F) :
    largestQ R b M.x k (H.top f) (H.bot f) = H.big f := by
  apply filter_congr
  intro i hi
  rw [hk,← power_eq,← h.radius hM H f hi]
  norm_cast

theorem Represents.chosen (h : Represents R Q b) (hM : M.d = d Q) (hg : M.Geometry)
    {k : I → ℤ} (hk : ∀ i, M.r i = rad (k i)) (H : Groups M) (f : F)
    (S : Finset I) (g : I → I) :
    chosenQ R b M.x M.y k (H.top f) (H.bot f) S g ↔ H.Selected f S g := by
  simp only [chosenQ,h.largest hM hk H f,Groups.Selected]
  apply or_congr
  · simp [Groups.radii]
  constructor
  · rintro ⟨i,hi,he,hg'⟩
    obtain ⟨hb,hb'⟩ := (h.best hM H f hg).mp hi
    exact ⟨H.R i,mem_image_of_mem _ hb,he.trans (h.same hM H f hb),hb',
      (h.shift hM S _ g).mpr hg'⟩
  rintro ⟨r,hr,he,hb,hg'⟩
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
  exact ⟨i,(h.best hM H f hg).mpr ⟨hi,hb⟩,he.trans (h.same hM H f hi).symm,
    (h.shift hM S _ g).mp hg'⟩

/-- Given the two lists, the median routine gives the exact values
required by the group data. Only the proof uses a real median witness. -/
noncomputable def groupsFromLists (h : Represents R Q b) (hM : M.d = d Q)
    (hg : M.Geometry) (U : Top M) : Groups M where
  toTop := U
  R i := radiusQ R b M.x (U.bot (M.color i)) i
  median f i hi := by
    have hc : M.color i = f := (mem_filter.mp (U.sub f hi)).2
    rw [hc]
    have hn := (card_pos.mpr ⟨i,hi⟩).trans_le (U.sizes f).1
    obtain ⟨r,hr⟩ := exists_median (U.bot f) (fun j => M.d (M.x i) (M.x j))
      (card_pos.mp hn) (fun _ => hg.nonneg _ _)
    have he := hr
    simp only [hM,← h.distance] at he
    have hh := (recover he (fun j => (h.dist_work _ _).bits)).1
    change Median _ _ (radiusQ R b M.x (U.bot f) i:ℝ)
    rw [show (radiusQ R b M.x (U.bot f) i:ℝ) = r from hh]
    exact hr

open scoped Classical in
theorem Represents.class_choices (h : Represents R Q b) (ht : 0 < t) (hn : 0 < n)
    (hQ : Test Q) (C : Class P (totalTest Q) (eps T) (w Q)) :
    let L := C.geom.selection
    ∃ k : C.I → ℤ, (∀ i, C.M.r i = rad (k i) ∧ k i ∈ indices (markCost n t b)) ∧
      ∀ f, chosenQ R b C.M.x C.M.y k (L.groups.top f) (L.groups.bot f) (L.S f) (L.g f) := by
  intro L
  obtain ⟨k,hk⟩ := h.marks ht hn hQ C
  exact ⟨k,hk,fun f => (h.chosen C.metric C.geom (fun i => (hk i).1) L.groups f _ _).mpr
    (L.selected f)⟩

end ThinTrees.Form.Prices
