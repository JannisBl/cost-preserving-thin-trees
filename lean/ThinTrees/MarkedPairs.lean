module

public import ThinTrees.MarkedGroups

@[expose] public section

/-! # Choosing a matching by cyclic shifts and applying the pair tests -/

noncomputable section
namespace ThinTrees.Marked.Instance

variable {I F V : Type} [DecidableEq I]

/-- A shift uses every bottom label once at each source as the offset varies.
The chosen offset maximizes the total gain for this enumeration. -/
def BestShift (S B : Finset I) (gain : I → I → ℝ) (g : I → I) : Prop :=
  ∃ hn : NeZero B.card, letI := hn
    ∃ (enum : Fin B.card ≃ ↥B) (pos : ↥S ↪ Fin B.card) (k : Fin B.card),
      let shift := fun (l : Fin B.card) (i : I) =>
        if hi : i ∈ S then (enum (pos ⟨i, hi⟩ + l)).val else i
      g = shift k ∧ ∀ l, ∑ i ∈ S, gain i (shift l i) ≤ ∑ i ∈ S, gain i (g i)

/-- Inject the source list into the bottom list and try all cyclic shifts.
The two uses of the group law are the no-collisions property in one shift
and the exact enumeration of the bottom list for each source. -/
def cyclicData {S B : Finset I} (hS : S.Nonempty) (hcard : S.card ≤ B.card)
    (gain : I → I → ℝ) (a : ℝ) (hmean : ∀ i ∈ S, B.card * a ≤ ∑ j ∈ B, gain i j) :
    {g : I → I // (∀ i ∈ S, g i ∈ B) ∧ Set.InjOn g ↑S ∧
      BestShift S B gain g ∧ S.card * a ≤ ∑ i ∈ S, gain i (g i)} := by
  have hn := (Finset.card_pos.mpr hS).trans_le hcard
  let _ : NeZero B.card := ⟨hn.ne'⟩
  let enum := B.equivFin.symm
  let pos := S.equivFin.toEmbedding.trans (Fin.castLEEmb hcard)
  let g := fun (k : Fin B.card) (i : I) => if hi : i ∈ S then (enum (pos ⟨i, hi⟩ + k)).val else i
  have htot : (∑ _k : Fin B.card, (S.card:ℝ) * a) ≤ ∑ k, ∑ i ∈ S, gain i (g k i) := by
    rw [Finset.sum_comm (f := fun k i => gain i (g k i))]
    calc
      _ = ∑ _i ∈ S, (B.card:ℝ) * a := by simp; ring
      _ ≤ _ := by
        refine Finset.sum_le_sum fun i hi => (hmean i hi).trans ?_
        have hc := ((Equiv.addLeft (pos ⟨i, hi⟩)).trans enum).sum_comp (fun j => gain i j.val)
        rw [Finset.sum_coe_sort] at hc
        simpa only [g, dite_eq_left hi, Equiv.trans_apply, Equiv.coe_addLeft] using hc.symm.le
  let w := fun k => ∑ i ∈ S, gain i (g k i)
  let best := Finset.univ.filter fun k => ∀ l, w l ≤ w k
  have hb : best.Nonempty := by
    obtain ⟨k,hk,hw⟩ := Finset.univ.exists_max_image w Finset.univ_nonempty
    exact ⟨k,Finset.mem_filter.mpr ⟨hk,fun l => hw l (Finset.mem_univ _)⟩⟩
  let k := best.min' hb
  have hk : ∀ l, w l ≤ w k := (Finset.mem_filter.mp (Finset.min'_mem _ hb)).2
  refine ⟨g k, fun i hi => ?_, ?_, ⟨inferInstance, enum, pos, k, rfl,hk⟩, ?_⟩
  · simp only [g, dite_eq_left hi]; exact Subtype.property _
  · intro i hi j hj heq
    change i ∈ S at hi
    change j ∈ S at hj
    simp only [g, dite_eq_left hi, dite_eq_left hj] at heq
    exact congrArg Subtype.val (pos.injective (add_right_cancel (enum.injective (Subtype.ext heq))))

  · obtain ⟨l,_,hmean'⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty htot
    exact hmean'.trans (hk l)

theorem cyclic {S B : Finset I} (hS : S.Nonempty) (hcard : S.card ≤ B.card)
    (gain : I → I → ℝ) (a : ℝ) (hmean : ∀ i ∈ S, B.card * a ≤ ∑ j ∈ B, gain i j) :
    ∃ g : I → I, (∀ i ∈ S, g i ∈ B) ∧ Set.InjOn g ↑S ∧
      BestShift S B gain g ∧ S.card * a ≤ ∑ i ∈ S, gain i (g i) :=
  ⟨_,(cyclicData hS hcard gain a hmean).property⟩

variable [Fintype I] [DecidableEq F] {M : Instance I F V}

namespace Groups

variable (G : Groups M) (h : M.Geometry)

theorem member {f : F} {R : ℝ} (hr : R ∈ G.radii f) : (G.group f R).Nonempty := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
  exact ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩

include h

theorem R_pos {f : F} {i : I} (hi : i ∈ G.big f) : 0 < G.R i := by
  linarith only [h.r_pos i, (Finset.mem_filter.mp hi).2]

theorem R_info {f : F} {R : ℝ} (hr : R ∈ G.radii f) :
    0 < R ∧ ∃ k : ℤ, R = 2 ^ k := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
  have hp := G.R_pos h hi
  exact ⟨hp, ((G.median f i (Finset.mem_filter.mp hi).1).2.resolve_left hp.ne').1⟩

theorem mean_gain {f : F} {i : I} (hi : i ∈ G.big f) :
    (G.bot f).card * (3 * G.R i / 16) ≤ ∑ j ∈ G.bot f, M.term M.d i j := by
  have hp := G.R_pos h hi
  obtain ⟨ht, hr⟩ := Finset.mem_filter.mp hi
  have hcount := ((G.median f i ht).2.resolve_left hp.ne').2
  let far := fun j => G.R i / 2 < M.d (M.x i) (M.x j)
  have hc : ((G.bot f).card:ℝ) ≤ 2 * ((G.bot f).filter far).card := by exact_mod_cast hcount
  calc
    _ ≤ ∑ j ∈ G.bot f, ((if far j then G.R i / 2 else 0) - G.R i / 16) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
        nsmul_eq_mul, nsmul_eq_mul]
      linarith only [mul_le_mul_of_nonneg_right hc hp.le]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j hj
      have hl : (if far j then G.R i / 2 else 0) ≤ M.d (M.x i) (M.x j) := by
        split
        · rename_i hf; exact le_of_lt hf
        exact h.nonneg _ _
      unfold term
      linarith only [hl, h.short i, h.short j, G.largest f i ht j hj, hr]

omit [DecidableEq I] [DecidableEq F] [Fintype I] in
theorem scaled_gain {k : ℕ} {R v : ℝ} (hk : 0 < k) (hR : 0 < R)
    (hv : k * (3 * R / 16) ≤ v) :
    3 / 32 * M.κ * (Real.sqrt k * R) ≤ M.coefficient k * v := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hs : 1 ≤ Real.sqrt k := by exact Real.one_le_sqrt.mpr hk'
  have hc : (0:ℝ) < ⌈Real.sqrt k⌉₊ := by linarith [Nat.le_ceil (Real.sqrt k)]
  have hb : (⌈Real.sqrt k⌉₊:ℝ) ≤ 2 * Real.sqrt k := by
    linarith [Nat.ceil_lt_add_one (Real.sqrt_nonneg k)]
  have hκ := h.κ_pos
  unfold coefficient
  rw [div_mul_eq_mul_div M.κ, le_div_iff₀ hc]
  calc
    _ ≤ 3 / 32 * M.κ * (Real.sqrt k * R) * (2 * Real.sqrt k) := by gcongr
    _ = M.κ * (k * (3 * R / 16)) := by
      linear_combination (3 / 16 * M.κ * R) * Real.sq_sqrt (show 0 ≤ (k:ℝ) by positivity)
    _ ≤ _ := by gcongr

omit h in
def size (f : F) (R : ℝ) := Real.sqrt (G.group f R).card * R

omit h in
def budget (f : F) := if he : (G.radii f).Nonempty then
  (G.radii f).sup' he (G.size f) else 0

omit h in
theorem size_le {f : F} {R : ℝ} (hr : R ∈ G.radii f) : G.size f R ≤ G.budget f := by
  rw [budget, dite_eq_left (show (G.radii f).Nonempty from ⟨R, hr⟩)]
  exact Finset.le_sup' _ hr

theorem budget_nn (f : F) : 0 ≤ G.budget f := by
  rcases (G.radii f).eq_empty_or_nonempty with he | ⟨R, hr⟩
  · simp [budget, he]
  exact (mul_nonneg (Real.sqrt_nonneg _) (G.R_info h hr).1.le).trans (G.size_le hr)

omit h in
def Selected (f : F) (S : Finset I) (g : I → I) : Prop :=
  (G.radii f = ∅ ∧ S = ∅) ∨
    ∃ R ∈ G.radii f, S = G.group f R ∧ G.size f R = G.budget f ∧
      BestShift S (G.bot f) (M.term M.d) g

/-- Compare squared scores, breaking ties by taking the least radius. -/
def pairs (f : F) :
    {p : Finset I × (I → I) // let S := p.1; let g := p.2
      (∀ i ∈ S, M.color i = f ∧ M.color (g i) = f ∧ g i ∉ S) ∧
      Set.InjOn g ↑S ∧ G.Selected f S g ∧ 3 / 32 * M.κ * G.budget f ≤
        M.coefficient S.card * ∑ i ∈ S, M.term M.d i (g i)} := by
  by_cases hn : (G.radii f).Nonempty
  case neg =>
    have he := Finset.not_nonempty_iff_eq_empty.mp hn
    exact ⟨(∅,id),by simp,Function.injective_id.injOn,.inl ⟨he,rfl⟩,by simp [budget,he]⟩
  let score := fun R => ((G.group f R).card:ℝ)*R^2
  let best := (G.radii f).filter fun R => ∀ r ∈ G.radii f, score r ≤ score R
  have hb : best.Nonempty := by
    obtain ⟨R,hr,hmax⟩ := (G.radii f).exists_max_image score hn
    exact ⟨R,Finset.mem_filter.mpr ⟨hr,hmax⟩⟩
  let R := best.min' hb
  have hr : R ∈ G.radii f := (Finset.mem_filter.mp (Finset.min'_mem _ hb)).1
  have hmax (r) (hr' : r ∈ G.radii f) : G.size f r ≤ G.size f R := by
    have h₁ := (G.R_info h hr).1
    have h₂ := (G.R_info h hr').1
    unfold size
    rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,mul_pow,
      Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    exact (Finset.mem_filter.mp (Finset.min'_mem _ hb)).2 r hr'
  have heq : G.budget f = G.size f R := by
    refine le_antisymm ?_ (G.size_le hr)
    rw [budget, dite_eq_left hn]
    exact Finset.sup'_le _ _ hmax
  let S := G.group f R
  have hh : S.Nonempty := G.member hr
  have hsub : S ⊆ G.big f := Finset.filter_subset _ _
  have htop : S ⊆ G.top f := hsub.trans (Finset.filter_subset _ _)
  let z := cyclicData hh ((Finset.card_le_card htop).trans (G.sizes f).1)
    (M.term M.d) (3 * R / 16) (fun i hi => by
      rw [← (Finset.mem_filter.mp (show i ∈ G.group f R from hi)).2]
      exact G.mean_gain h (hsub hi))
  let g := z.val
  have hg := z.property.1
  have hinj := z.property.2.1
  have hshift := z.property.2.2.1
  have hgain := z.property.2.2.2
  refine ⟨(S,g), ?_, hinj, .inr ⟨R, hr, rfl, heq.symm, hshift⟩, ?_⟩
  · intro i hi
    obtain ⟨hm, hnot⟩ := Finset.mem_sdiff.mp (hg i hi)
    exact ⟨(Finset.mem_filter.mp (G.sub f (htop hi))).2, (Finset.mem_filter.mp hm).2,
      fun hgi => hnot (htop hgi)⟩
  · dsimp only
    rw [heq]
    exact scaled_gain h (Finset.card_pos.mpr hh) (G.R_info h hr).1 hgain

/-- Maximize √kR in one colour and find an injection into its bottom marks. -/
theorem choose_pairs (f : F) :
    ∃ (S : Finset I) (g : I → I), (∀ i ∈ S, M.color i = f ∧ M.color (g i) = f ∧ g i ∉ S) ∧
      Set.InjOn g ↑S ∧ G.Selected f S g ∧ 3 / 32 * M.κ * G.budget f ≤
        M.coefficient S.card * ∑ i ∈ S, M.term M.d i (g i) := by
  exact ⟨_,_,(G.pairs h f).property⟩

end Groups

variable [Fintype F]

/-- For each source mark in the selected group of its colour include one term. -/
def demand (M : Instance I F V) (S : F → Finset I) (g : F → I → I) (i j : I) :=
  if i ∈ S (M.color i) ∧ g (M.color i) i = j then M.coefficient (S (M.color i)).card else 0

omit [DecidableEq F] in
theorem demand_eval (S : F → Finset I) (g : F → I → I) (u : V → V → ℝ)
    (hs : ∀ f, ∀ i ∈ S f, M.color i = f) :
    M.form (M.demand S g) u = ∑ f, M.coefficient (S f).card * ∑ i ∈ S f, M.term u i (g f i) := by
  classical
  unfold form
  rw [← Finset.sum_fiberwise Finset.univ M.color]
  apply Finset.sum_congr rfl
  intro f _
  rw [Finset.mul_sum]
  have hsub : S f ⊆ Finset.univ.filter (fun i => M.color i = f) :=
    fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs f i hi⟩
  rw [← Finset.sum_subset hsub (f := fun i => ∑ j, M.demand S g i j * M.term u i j)
    (by intro i hi hnot; simp [demand, (Finset.mem_filter.mp hi).2, hnot])]
  exact Finset.sum_congr rfl fun i hi => by simp [demand, hs f i hi, hi]

/-- One matching for each quotient, chosen before any pair test.
The same grouping is used for the packing argument and for the pair form. -/
structure Selection (M : Instance I F V) where
  groups : Groups M
  S : F → Finset I
  g : F → I → I
  color (f : F) (i : I) : i ∈ S f → M.color i = f ∧ M.color (g f i) = f ∧ g f i ∉ S f
  inj (f : F) : Set.InjOn (g f) ↑(S f)
  selected (f : F) : groups.Selected f (S f) (g f)
  gain (f : F) : 3 / 32 * M.κ * groups.budget f ≤
    M.coefficient (S f).card * ∑ i ∈ S f, M.term M.d i (g f i)

def Geometry.selection (h : M.Geometry) : Selection M := by
  let G := h.sortedGroups
  let p := G.pairs h
  exact ⟨G,fun f => (p f).val.1,fun f => (p f).val.2,fun f => (p f).property.1,
    fun f => (p f).property.2.1,fun f => (p f).property.2.2.1,fun f => (p f).property.2.2.2⟩

/-- Only nonempty selected lists need a program, one per colour together
with its single-site deletion variants. -/
structure Selection.Passes (L : Selection M) : Prop where
  branch : ∃ (j m : F → (V → Bool) → ℝ),
    (∀ s, ∑ f, j f s ≤ M.A s) ∧ (∀ s, ∑ f, m f s ≤ 4 * M.A s) ∧
    (∀ f s, 0 ≤ j f s + 5 * m f s) ∧
    ∀ f, (L.S f).Nonempty → ∀ s, M.coefficient (L.S f).card *
      (∑ i ∈ L.S f, if M.opp s i (L.g f i) then (1:ℝ) else 0) ≤ j f s + 5 * m f s

theorem PairTests.passes (h : M.PairTests) (L : Selection M) : L.Passes := by
  obtain ⟨j,m,hj,hm,hn,ht⟩ := h.branch
  exact ⟨j,m,hj,hm,hn,fun f hs => ht f _ _ hs (L.color f) (L.inj f)⟩

/-- The certificate uses the computed cyclic matching itself. -/
theorem Selection.selected_certificate (L : Selection M) (h : M.Geometry) (test : L.Passes) :
    let z := M.demand L.S L.g
    M.Certificate z ∧ 3 / 32 * M.κ * (∑ f, L.groups.budget f) ≤ M.form z M.d := by
  obtain ⟨j, m, hj, hm, hnn, htest⟩ := test.branch
  let S := L.S
  let g := L.g
  let G := L.groups
  have hs := L.color
  have hg := L.gain
  have hcolor (f : F) (i : I) (hi : i ∈ S f) := (hs f i hi).1
  have hgain : 3 / 32 * M.κ * (∑ f, G.budget f) ≤ M.form (M.demand S g) M.d := by
    rw [demand_eval S g M.d hcolor, Finset.mul_sum]
    exact Finset.sum_le_sum fun f _ => hg f
  refine ⟨?_, hgain⟩
  change M.Certificate (M.demand S g)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i k
    unfold demand
    split
    · exact h.coeff_nn _
    exact le_rfl
  · intro i
    by_cases hi : i ∈ S (M.color i)
    · simpa [demand, hi] using h.coeff_le (S (M.color i)).card
    · simpa [demand, hi] using h.κ_pos.le
  · intro s
    rw [demand_eval S g _ hcolor]
    calc
      _ ≤ ∑ f, (j f s + 5 * m f s) := by
        apply Finset.sum_le_sum
        intro f _
        rcases (S f).eq_empty_or_nonempty with he | hn
        · simpa [he] using hnn f s
        exact (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ => M.term_cut s i (g f i)) (h.coeff_nn _)).trans
            (htest f hn s)
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        linarith only [hj s, hm s]
  · have hb : 0 ≤ ∑ f, G.budget f := Finset.sum_nonneg fun f _ => G.budget_nn h f
    exact (mul_nonneg (mul_nonneg (by norm_num) h.κ_pos.le) hb).trans hgain
  · intro i k
    unfold demand
    split
    · exact Or.inr ⟨_,Finset.card_le_univ _,rfl⟩
    · exact Or.inl rfl

theorem Selection.pair_certificate (L : Selection M) (h : M.Geometry) (test : L.Passes) :
    ∃ z, M.Certificate z ∧ 3 / 32 * M.κ * (∑ f, L.groups.budget f) ≤ M.form z M.d := by
  exact ⟨_, L.selected_certificate h test⟩

end ThinTrees.Marked.Instance
