module

public import ThinTrees.LightPositions

@[expose] public section

/-! # The subdivided graph is simple and has a light spanning path -/

noncomputable section
namespace ThinTrees.Chords.Data.Road
open Finset
open scoped Classical
variable {V E : Type} [Fintype V] {x : Data V E} {ord : Order V} {ξ : ℝ}
variable (P : Road x ord ξ) {a b : V}

theorem gap (hab : (ord a).val ≤ (ord b).val) :
    P.slot b = P.slot a ∨ P.slot a + 3 ≤ P.slot b := by
  refine between (ord := ord) (a := a) (p := fun c =>
    P.slot c = P.slot a ∨ P.slot a + 3 ≤ P.slot c) (Or.inl rfl) ?_ hab
  intro i j h h'
  rw [P.slot_step h]
  by_cases hi : 0 < P.count i
  · have := (P.cuts i hi).1
    omega
  · omega

theorem no_segment (a b : V) : P.slot a + 1 ≠ P.slot b := by
  rcases le_total (ord a).val (ord b).val with h|h
  · have := P.gap h
    omega
  · have := P.slot_mono h
    omega

theorem along {keep : E → Prop} (hab : (ord a).val ≤ (ord b).val) :
    x.Walk (consecutive ord) keep a b (P.cost (P.slot b) - P.cost (P.slot a)) ∧
    x.Walk (consecutive ord) keep b a (P.cost (P.slot b) - P.cost (P.slot a)) := by
  refine between (ord := ord) (a := a) (p := fun c =>
    x.Walk (consecutive ord) keep a c (P.cost (P.slot c) - P.cost (P.slot a)) ∧
    x.Walk (consecutive ord) keep c a (P.cost (P.slot c) - P.cost (P.slot a))) ?_ ?_ hab
  · rw [sub_self]
    exact ⟨.nil _,.nil _⟩
  intro i j h h'
  have hs : x.Walk (consecutive ord) keep i j (x.N i j) := by
    simpa using Walk.cons (Link.path (x := x) (adj := consecutive ord) (keep := keep)
      (a := i) (b := j) (Or.inl h)) (Walk.nil j)
  have hr : x.Walk (consecutive ord) keep j i (x.N i j) := by
    rw [P.symm]
    simpa using Walk.cons (Link.path (x := x) (adj := consecutive ord) (keep := keep)
      (a := j) (b := i) (Or.inr h)) (Walk.nil i)
  rw [P.cost_step h,add_sub_right_comm]
  refine ⟨h'.1.append hs,?_⟩
  rw [add_comm]
  exact hr.append h'.2

theorem path (a b : V) (keep : E → Prop) :
    x.Walk (consecutive ord) keep a b |P.cost (P.slot a) - P.cost (P.slot b)| := by
  rcases le_total (ord a).val (ord b).val with h|h
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (P.cost_mono (P.slot_mono h)))]
    exact (P.along h).1
  · rw [abs_of_nonneg (sub_nonneg.mpr (P.cost_mono (P.slot_mono h)))]
    exact (P.along h).2

theorem zero (h : P.slot a = P.slot b) : x.zeroConnected (consecutive ord) a b := by
  simpa [zeroConnected,h] using P.path a b (fun _ => False)

def net (P : Road x ord ξ) : Light.Network ℕ (E ⊕ ℕ) where
  vertices := range (P.stop + 1)
  edges := x.J.disjSum (range P.stop)
  src := Sum.elim (P.slot ∘ x.left) id
  dst := Sum.elim (P.slot ∘ x.right) Nat.succ
  weight := Sum.elim x.w P.segment

def base (P : Road x ord ξ) : Finset (E ⊕ ℕ) := (∅ : Finset E).disjSum (range P.stop)

theorem base_weight : ∑ e ∈ P.base, P.net.weight e = x.pathWeight ord := by
  rw [base,sum_disjSum,sum_empty,zero_add]
  exact P.cost_stop

theorem base_walk {i j : ℕ} (hij : i ≤ j) (hj : j ≤ P.stop) :
    ∃ s, P.net.Route P.base i j s := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨_,.nil _⟩
  | succ k hk ih =>
    obtain ⟨s,hw⟩ := ih (by omega)
    have he : (Sum.inr k : E ⊕ ℕ) ∈ P.base := inr_mem_disjSum.mpr (mem_range.mpr hj)
    exact ⟨_,hw.append (.cons he (Or.inl ⟨rfl,rfl⟩) (.nil _))⟩

theorem spanning : P.net.Spanning P.base := by
  constructor
  · rintro (e|i) he
    · exact False.elim (notMem_empty e (inl_mem_disjSum.mp he))
    · exact inr_mem_disjSum.mpr (inr_mem_disjSum.mp he)
  intro i hi j hj
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  rcases le_total i j with h|h
  · exact P.base_walk h hj'
  · obtain ⟨s,hw⟩ := P.base_walk h hi'
    exact ⟨s,hw.reverse⟩

theorem min_edge (e : E ⊕ ℕ) (he : e ∈ P.net.edges) : ξ ≤ P.net.weight e := by
  cases e with
  | inl e =>
    change ξ ≤ x.w e
    linarith only [P.scale.2.1 e (inl_mem_disjSum.mp he),P.scale.1]
  | inr i => exact (P.segment_bounds (mem_range.mp (inr_mem_disjSum.mp he))).1

theorem unique_chord {e f : E} (he : e ∈ x.J) (hf : f ∈ x.J)
    (hj : P.net.joins (.inl e) (P.slot (x.left f)) (P.slot (x.right f))) : e = f := by
  by_contra hne
  rcases le_total (x.w f) (x.w e) with h|h
  · apply P.clean.2 e he f hf hne h
    rcases hj with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact Or.inl ⟨P.zero ha,P.zero hb.symm⟩
    · exact Or.inr ⟨P.zero ha,P.zero hb.symm⟩
  · apply P.clean.2 f hf e he (Ne.symm hne) h
    rcases hj with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact Or.inl ⟨P.zero ha.symm,P.zero hb⟩
    · exact Or.inr ⟨P.zero hb.symm,P.zero ha⟩

theorem simple : P.net.Simple where
  ends e he := by
    cases e with
    | inl e => exact ⟨mem_range.mpr (Nat.lt_succ_of_le (P.slot_le _)),
        mem_range.mpr (Nat.lt_succ_of_le (P.slot_le _))⟩
    | inr i =>
      have hh : i < P.stop := mem_range.mp (inr_mem_disjSum.mp he)
      exact ⟨mem_range.mpr (Nat.lt_succ_of_lt hh),mem_range.mpr (Nat.succ_lt_succ hh)⟩
  positive e he := P.scale.1.trans_le (P.min_edge e he)
  loopless e he := by
    cases e with
    | inl e => exact fun h => P.clean.1 e (inl_mem_disjSum.mp he) (P.zero h)
    | inr i => exact Nat.ne_of_lt (Nat.lt_succ_self i)
  unique e he f hf hj := by
    rcases e with e|i <;> rcases f with f|j
    · exact congrArg Sum.inl (P.unique_chord (inl_mem_disjSum.mp he) (inl_mem_disjSum.mp hf) hj)
    · simp only [Light.Network.joins,net,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,id_eq] at hj
      rcases hj with ⟨ha,hb⟩|⟨ha,hb⟩
      · exact False.elim (P.no_segment (x.left e) (x.right e) (by omega))
      · exact False.elim (P.no_segment (x.right e) (x.left e) (by omega))
    · simp only [Light.Network.joins,net,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,id_eq] at hj
      rcases hj with ⟨ha,hb⟩|⟨ha,hb⟩
      · exact False.elim (P.no_segment (x.left f) (x.right f) (by omega))
      · exact False.elim (P.no_segment (x.right f) (x.left f) (by omega))
    · change (i = j ∧ i+1 = j+1) ∨ (i = j+1 ∧ i+1 = j) at hj
      exact congrArg Sum.inr (by omega)

end ThinTrees.Chords.Data.Road
