module

public import ThinTrees.LightNetwork

@[expose] public section

/-! # Lifting walks and source clusters from the subdivided graph -/

noncomputable section
namespace ThinTrees.Chords.Data.Road
open Finset
open scoped Classical
variable {V E : Type} [Fintype V] {x : Data V E} {ord : Order V} {ξ : ℝ}
variable (P : Road x ord ξ) {a b : V} {i j : ℕ} {s : ℝ} {F : Finset (E ⊕ ℕ)}

theorem segment_distance {l : ℕ} (h : P.net.joins (.inr l) i j) :
    |P.cost i - P.cost j| = P.segment l := by
  change (l = i ∧ l+1 = j) ∨ (l = j ∧ l+1 = i) at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp [cost_inc,abs_of_nonneg (P.segment_nn _)]

theorem chord {e : E} (he : e ∈ F.toLeft) (he' : e ∈ x.J)
    (h : P.net.joins (.inl e) i j) :
    ∃ a b, i = P.slot a ∧ j = P.slot b ∧ x.Walk (consecutive ord) (· ∈ F.toLeft) a b (x.w e) := by
  rcases h with ⟨hi,hj⟩|⟨hj,hi⟩
  · refine ⟨x.left e,x.right e,hi.symm,hj.symm,?_⟩
    simpa [w,n] using Walk.cons (Link.chord (x := x) (adj := consecutive ord)
      (keep := (· ∈ F.toLeft)) e he' he) (Walk.nil _)
  · refine ⟨x.right e,x.left e,hi.symm,hj.symm,?_⟩
    have h' := Walk.cons (Link.reverse (x := x) (adj := consecutive ord)
      (keep := (· ∈ F.toLeft)) e he' he) (Walk.nil _)
    rw [P.symm] at h'
    simpa [w,n] using h'

/-- Include the two possibly partial path links at the ends. For an old
endpoint its extra cost is zero. Each segment uses the ordinary triangle
inequality on the subdivided line. At a chord the two portions concatenate
at old endpoints, even after arbitrarily many zero links were contracted. -/
theorem lift_aux (hf : F ⊆ P.net.edges) (h : P.net.Route F i j s) (a b : V) :
    ∃ r, x.Walk (consecutive ord) (· ∈ F.toLeft) a b r ∧
      r ≤ |P.cost (P.slot a) - P.cost i| + s + |P.cost j - P.cost (P.slot b)| := by
  induction h generalizing a with
  | nil v =>
    rw [add_zero]
    exact ⟨_,P.path a b _,abs_sub_le _ _ _⟩
  | @cons e u v z len he huv _ ih =>
    cases e with
    | inl e =>
      obtain ⟨c,c',rfl,rfl,hcc⟩ := P.chord (mem_toLeft.mpr he) (inl_mem_disjSum.mp (hf he)) huv
      obtain ⟨r,hw,hr⟩ := ih c'
      rw [sub_self,abs_zero,zero_add] at hr
      refine ⟨_,(P.path a c _).append (hcc.append hw),?_⟩
      change _ ≤ _ + (x.w e + len) + _
      linarith only [hr]
    | inr l =>
      obtain ⟨r,hw,hr⟩ := ih a
      have hh := abs_sub_le (P.cost (P.slot a)) (P.cost u) (P.cost v)
      rw [P.segment_distance huv] at hh
      refine ⟨r,hw,?_⟩
      change _ ≤ _ + (P.segment l + len) + _
      linarith only [hr,hh]

theorem lift (hf : F ⊆ P.net.edges) (h : P.net.Route F (P.slot a) (P.slot b) s) :
    ∃ r, x.Walk (consecutive ord) (· ∈ F.toLeft) a b r ∧ r ≤ s := by
  simpa using P.lift_aux hf h a b

theorem chords_subset (hf : F ⊆ P.net.edges) : F.toLeft ⊆ x.J :=
  fun _ he => inl_mem_disjSum.mp (hf (mem_toLeft.mp he))

theorem chord_weight (F : Finset (E ⊕ ℕ)) :
    (∑ e ∈ F.toLeft, x.w e) ≤ ∑ e ∈ F, P.net.weight e := by
  rw [sum_sum_eq_sum_toLeft_add_sum_toRight]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => P.segment_nn i)

theorem sources {δ χ : ℝ} (h : x.SparseOracle (consecutive ord) ξ δ χ) :
    P.net.Sources δ χ := by
  intro L hL r hr C hd F hf hw hc
  have hrep (i : Fin r) : ∃ a : V, (∃ b, P.slot b ∈ C i) → P.slot a ∈ C i := by
    by_cases h' : ∃ b, P.slot b ∈ C i
    · obtain ⟨b,hb⟩ := h'
      exact ⟨b,fun _ => hb⟩
    · exact ⟨P.start,fun hh => False.elim (h' hh)⟩
  choose rep hrep' using hrep
  have hcov : x.Covered (consecutive ord) F.toLeft rep (δ*L) := by
    intro e he a ha
    have hh : ∃ i, P.slot a ∈ C i := by
      obtain ⟨hl,hr'⟩ := hc (.inl e) (mem_toLeft.mp he)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl
      · exact hl
      · exact hr'
    obtain ⟨i,hi⟩ := hh
    obtain ⟨s,hs,hs'⟩ := hd i _ hi _ (hrep' i ⟨a,hi⟩)
    obtain ⟨l,hl,hl'⟩ := P.lift (Subset.refl _) hs
    exact ⟨i,l,hl.mono (fun _ _ => trivial),hl'.trans hs'⟩
  have hsite (i : ℕ) : ∃ j : Fin r, i ∈ F.toRight → i ∈ C j := by
    by_cases hi : i ∈ F.toRight
    · obtain ⟨j,hj⟩ := (hc (.inr i) (mem_toRight.mp hi)).1
      exact ⟨j,fun _ => hj⟩
    · exact ⟨⟨0,hr⟩,fun hh => False.elim (hi hh)⟩
  choose site hsite' using hsite
  rw [sum_sum_eq_sum_toLeft_add_sum_toRight]
  refine h L hL r hr rep F.toLeft (P.chords_subset hf)
    (fun e he => hw (.inl e) (mem_toLeft.mp he)) hcov F.toRight P.segment site ?_ ?_
  · intro i hi
    have he := mem_toRight.mp hi
    exact ⟨(hw _ he).1,(hw _ he).2,(P.segment_bounds
      (mem_range.mp (inr_mem_disjSum.mp (hf he)))).2⟩
  · intro i hi j hj he hne
    have hh := hsite' j hj
    rw [← he] at hh
    obtain ⟨s,hs,hs'⟩ := hd (site i) i (hsite' i hi) j hh
    exact ((hs.lower P.min_edge P.scale.1).2 hne).trans hs'

end ThinTrees.Chords.Data.Road
