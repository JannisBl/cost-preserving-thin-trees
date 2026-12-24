module

public import ThinTrees.Clusters

@[expose] public section

/-!
# The initial value of the convex relaxation (`lem:root`)

We bound the outdegree of the graph on useful symbols and choose a heaviest
class of the greedy colouring. The spanner input is separated from the estimates
using the resulting independent set.
-/

noncomputable section

namespace ThinTrees.Chords.Data

variable {V E : Type*} [Fintype E] {x : Data V E}

namespace Relaxed

/-- All the selected grid rows are still available on the smaller set. -/
theorem restrict (h : x.Relaxed) {J : Finset E} (hj : J ⊆ x.J) :
    (x.restrict J).Relaxed where
  ε_pos := h.ε_pos
  ε_le := h.ε_le
  N_nonneg := h.N_nonneg
  N_symm := h.N_symm
  N_diag := h.N_diag
  N_triangle := h.N_triangle
  D_nonneg e he := h.D_nonneg e (hj he)
  D_symm e he := h.D_symm e (hj he)
  D_diag e he := h.D_diag e (hj he)
  residual_triangle e he := h.residual_triangle e (hj he)
  score_le e he := h.score_le e (hj he)
  useful e he := h.useful e (hj he)
  grid e he := h.grid e (hj he)
  qc e he := h.qc e (hj he)
  ψ_le e he := h.ψ_le e (hj he)
  own e he := h.own e (hj he)
  bessel e he := h.bessel e (hj he)
  tangent e g he hg := h.tangent e g (hj he) (hj hg)

/-- We may even count the diagonal among the outgoing arcs. -/
theorem outdegree (h : x.Relaxed) {e : E} (he : e ∈ x.J) (S : Finset E) :
    (∑ g ∈ S, if x.ε / 2 ≤ x.r e g then (1 : ℝ) else 0) ≤ 8 * x.A / x.ε^2 := by
  have hA := h.A_pos
  obtain ⟨_, hsum, _, hcu⟩ := h.root_bias he
  apply (le_div_iff₀ (pow_pos h.ε_pos 2)).mpr
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ g ∈ S, 4 * x.r e g ^ 2 := by
      apply Finset.sum_le_sum
      intro g _
      split
      · rename_i hg
        linarith only [pow_le_pow_left₀ (show 0 ≤ x.ε / 2 by linarith [h.ε_pos]) hg 2]
      · simp; positivity
    _ ≤ ∑ g, 4 * x.r e g ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (by intros; positivity)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      linarith only [hsum, mul_le_mul_of_nonneg_left hcu hA.le]

/-- Counting both ends of each arc bounds the average degree of every induced
subgraph. We can therefore remove a vertex of degree at most 16A/ε². -/
theorem small_degree (h : x.Relaxed) {S : Finset E} (hS : S ⊆ x.J) (hs : S.Nonempty) :
    ∃ e ∈ S, (S.filter fun g => x.ε / 2 ≤ x.r e g ∨ x.ε / 2 ≤ x.r g e).card ≤
      ⌊16 * x.A / x.ε^2⌋₊ := by
  let arc := fun e g => if x.ε / 2 ≤ x.r e g then (1 : ℝ) else 0
  let deg := fun e => ((S.filter fun g => x.ε / 2 ≤ x.r e g ∨ x.ε / 2 ≤ x.r g e).card : ℝ)
  have hdeg : (∑ e ∈ S, deg e) ≤ ∑ _e ∈ S, 16 * x.A / x.ε^2 := by
    calc
      _ ≤ ∑ e ∈ S, ∑ g ∈ S, (arc e g + arc g e) := by
        apply Finset.sum_le_sum
        intro e _
        unfold deg
        rw [← Finset.sum_boole]
        apply Finset.sum_le_sum
        intro g _
        by_cases heg : x.ε / 2 ≤ x.r e g <;> by_cases hge : x.ε / 2 ≤ x.r g e <;>
          simp [arc, heg, hge]
      _ = ∑ e ∈ S, 2 * ∑ g ∈ S, arc e g := by
        simp only [Finset.sum_add_distrib, two_mul]
        rw [Finset.sum_comm (f := fun e g => arc g e)]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro e he
        dsimp [arc]
        rw [show 16 * x.A / x.ε^2 = 2 * (8 * x.A / x.ε^2) by ring]
        exact mul_le_mul_of_nonneg_left (h.outdegree (hS he) S) (by norm_num)
  obtain ⟨e, he, hle⟩ := Finset.exists_le_of_sum_le hs hdeg
  exact ⟨e, he, Nat.le_floor hle⟩

/-- Colour in reverse order of removal. -/
theorem greedy_colour (h : x.Relaxed) (S : Finset E) (hS : S ⊆ x.J) :
    ∃ col : E → Fin (⌊16 * x.A / x.ε^2⌋₊ + 1),
      ∀ e ∈ S, ∀ g ∈ S, e ≠ g → x.ε / 2 ≤ x.r e g → col e ≠ col g := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hs
    · exact ⟨fun _ => 0, by simp⟩
    obtain ⟨e, he, hdeg⟩ := h.small_degree hS hs
    obtain ⟨col, hcol⟩ := ih (S.erase e) (Finset.erase_ssubset he) ((Finset.erase_subset e S).trans hS)
    let N := S.filter fun g => x.ε / 2 ≤ x.r e g ∨ x.ε / 2 ≤ x.r g e
    have hlt : (N.image col).card < (Finset.univ : Finset (Fin (⌊16 * x.A / x.ε^2⌋₊ + 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt (Finset.card_image_le.trans hdeg) (Nat.lt_succ_self _)
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨Function.update col e i, ?_⟩
    intro a ha b hb hne hab
    by_cases hae : a = e
    · subst a
      rw [Function.update_self, Function.update_of_ne hne.symm]
      exact fun heq => hi (Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, Or.inl hab⟩, heq.symm⟩)
    by_cases hbe : b = e
    · subst b
      rw [Function.update_self, Function.update_of_ne hae]
      exact fun heq => hi (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, Or.inr hab⟩, heq⟩)
    rw [Function.update_of_ne hae, Function.update_of_ne hbe]
    exact hcol a (Finset.mem_erase.mpr ⟨hae, ha⟩) b (Finset.mem_erase.mpr ⟨hbe, hb⟩) hne hab

/-- Equation `eq:color`. The selected set is a heaviest colour class, with the
same relaxation variables, and no arc in either direction between its members. -/
theorem heaviest (h : x.Relaxed) :
    ∃ J ⊆ x.J, (x.restrict J).Feasible ∧
      ∑ e ∈ x.J, x.n e ≤ (1 + 16 * x.A / x.ε^2) * ∑ e ∈ J, x.n e := by
  obtain ⟨col, hcol⟩ := h.greedy_colour x.J (Finset.Subset.refl _)
  let fiber := fun i => x.J.filter fun e => col e = i
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image
    (fun i => ∑ e ∈ fiber i, x.n e) Finset.univ_nonempty
  have hsub : fiber i ⊆ x.J := Finset.filter_subset _ _
  refine ⟨fiber i, hsub, ⟨h.restrict hsub, ?_⟩, ?_⟩
  · intro e g he hg hne
    obtain ⟨he', hei⟩ := Finset.mem_filter.mp he
    obtain ⟨hg', hgi⟩ := Finset.mem_filter.mp hg
    exact lt_of_not_ge fun heg => hcol e he' g hg' hne heg (hei.trans hgi.symm)
  · calc
      _ = ∑ j, ∑ e ∈ fiber j, x.n e := (Finset.sum_fiberwise x.J col x.n).symm
      _ ≤ ∑ _j : Fin (⌊16 * x.A / x.ε^2⌋₊ + 1), ∑ e ∈ fiber i, x.n e := Finset.sum_le_sum hi
      _ ≤ _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun e he => (h.n_pos (hsub he)).le)
        have := h.A_pos
        linarith only [Nat.floor_le (show 0 ≤ 16 * x.A / x.ε^2 by positivity)]

end Relaxed

section Preparation

variable {adj : V → V → Prop} {keep keep' : E → Prop} {a b c : V} {r s : ℝ}

omit [Fintype E] in
theorem Walk.mono (P : x.Walk adj keep a b r) (h : ∀ e, keep e → keep' e) :
    x.Walk adj keep' a b r := by
  induction P with
  | nil => exact .nil _
  | cons step _ ih =>
    refine .cons ?_ ih
    cases step with
    | path h' => exact .path h'
    | chord g hg hk => exact .chord g hg (h g hk)
    | reverse g hg hk => exact .reverse g hg (h g hk)

omit [Fintype E] in
theorem Walk.append (P : x.Walk adj keep a b r) (Q : x.Walk adj keep b c s) :
    x.Walk adj keep a c (r + s) := by
  induction P with
  | nil => simpa using Q
  | cons step _ ih =>
    rw [add_assoc]
    exact .cons step (ih Q)

/-- A zero-length walk along the path, witnessing an identification under contraction. -/
def zeroConnected (x : Data V E) (adj : V → V → Prop) (a b : V) : Prop :=
  x.Walk adj (fun _ => False) a b 0

/-- No chord becomes a loop or parallel to another chord upon contraction. For
a prospective parallel pair we name one of maximum length first. -/
def Clean (x : Data V E) (adj : V → V → Prop) : Prop :=
  (∀ e ∈ x.J, ¬ x.zeroConnected adj (x.left e) (x.right e)) ∧
  (∀ e ∈ x.J, ∀ g ∈ x.J, e ≠ g → x.w g ≤ x.w e →
    ¬ ((x.zeroConnected adj (x.left e) (x.left g) ∧
        x.zeroConnected adj (x.right g) (x.right e)) ∨
       (x.zeroConnected adj (x.left e) (x.right g) ∧
        x.zeroConnected adj (x.left g) (x.right e))))

theorem Relaxed.w_pos (h : x.Relaxed) {e : E} (he : e ∈ x.J) : 0 < x.w e :=
  lt_of_lt_of_le (half_pos (h.n_pos he)) (h.weight_bounds he).1

theorem Feasible.clean (h : x.Feasible) (adj : V → V → Prop) : x.Clean adj := by
  constructor
  · intro e he P
    have hu : x.n e ≤ 2 * 0 := h.le_twice_length P
    linarith only [hu, h.n_pos he]
  intro e he g hg hne hle hpar
  have hdetour : x.Walk adj (fun f => e ≠ f) (x.left e) (x.right e) (x.w g) := by
    rcases hpar with ⟨P, Q⟩ | ⟨P, Q⟩
    · have hwalk := Walk.append
        (Walk.mono P (keep' := fun f => e ≠ f) (by simp))
        (.cons (.chord g hg hne) (Walk.mono Q (by simp)))
      simpa only [w, n, zero_add, add_zero] using hwalk
    · have hwalk := Walk.append
        (Walk.mono P (keep' := fun f => e ≠ f) (by simp))
        (.cons (.reverse g hg hne) (Walk.mono Q (by simp)))
      rw [h.N_symm (x.right g) (x.left g)] at hwalk
      simpa only [w, n, zero_add, add_zero] using hwalk
  linarith only [h.essential he hdetour, hle, mul_pos h.κ_pos (h.w_pos he)]

/-- The equal-length subdivision of a positive link has no parallel edge with
an original chord. Every new segment lies in [ξ, 2ξ]. -/
theorem subdivision {ξ w : ℝ} (hξ : 0 < ξ) (hw : 4 * ξ < w) :
    let k := ⌈w / (2 * ξ)⌉₊
    2 < k ∧ ξ ≤ w / k ∧ w / k ≤ 2 * ξ ∧ (k : ℝ) * (w / k) = w := by
  let k := ⌈w / (2 * ξ)⌉₊
  have hpos : 0 < 2 * ξ := by positivity
  have hlo : w ≤ (k : ℝ) * (2 * ξ) := (div_le_iff₀ hpos).mp (Nat.le_ceil _)
  have hhi : ((k : ℝ) - 1) * (2 * ξ) < w :=
    (lt_div_iff₀ hpos).mp (by
      dsimp [k]
      linarith only [Nat.ceil_lt_add_one (show 0 ≤ w / (2 * ξ) from
        div_nonneg (by linarith) hpos.le)])
  have hk : 2 < (k : ℝ) := by
    apply (mul_lt_mul_iff_left₀ hpos).mp
    linarith
  have hk0 : 0 < (k : ℝ) := by linarith
  refine ⟨by exact_mod_cast hk, (le_div_iff₀ hk0).mpr ?_, (div_le_iff₀ hk0).mpr ?_,
    mul_div_cancel₀ _ hk0.ne'⟩ <;> linarith

/-- A common subdivision scale, independent of the denominators of all lengths. -/
def SmallScale (x : Data V E) (ξ : ℝ) : Prop :=
  0 < ξ ∧ (∀ e ∈ x.J, 4 * ξ < x.w e) ∧ ∀ a b, 0 < x.N a b → 4 * ξ < x.N a b

theorem Relaxed.exists_scale [Fintype V] (h : x.Relaxed) (hne : x.J.Nonempty) :
    ∃ ξ, x.SmallScale ξ := by
  classical
  let L := x.J.image x.w ∪
    (Finset.univ.image fun p : V × V => x.N p.1 p.2).filter (0 < ·)
  obtain ⟨e, he⟩ := hne
  have hne' : L.Nonempty := ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem x.w he)⟩
  obtain ⟨m, hm, hmin⟩ := L.exists_min_image id hne'
  have hpos : 0 < m := by
    rcases Finset.mem_union.mp hm with h1 | h2
    · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp h1
      exact h.w_pos hg
    · exact (Finset.mem_filter.mp h2).2
  refine ⟨m / 8, by positivity, ?_, ?_⟩
  · intro g hg
    have hle : m ≤ x.w g := hmin _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hg))
    linarith
  · intro a b hab
    have hle : m ≤ x.N a b := hmin _ (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(a, b), Finset.mem_univ _, rfl⟩, hab⟩))
    linarith

end Preparation

section Oracle

variable [Fintype V] [DecidableEq E] {p : E → ℝ} {adj : V → V → Prop}

/-- Coefficient in the dyadic bin estimate. -/
def density (ε : ℝ) : ℝ := 245760 * (ε ^ 8)⁻¹ * Real.log (2 / ε)

/-- The original endpoints of the chosen source edges are covered by short
walks to the representatives of their clusters. -/
def Covered (x : Data V E) (adj : V → V → Prop) (F : Finset E)
    {r : ℕ} (rep : Fin r → V) (radius : ℝ) : Prop :=
  ∀ e ∈ F, ∀ a ∈ [x.left e, x.right e], ∃ i len,
    x.Walk adj (fun _ => True) a (rep i) len ∧ len ≤ radius

/-- Any scale [L,2L) meets at most two dyadic bins of left endpoint ≥ L/2. -/
theorem Feasible.two_bins (h : x.Feasible) (hK : x.Kernels p) {F : Finset E} (hF : F ⊆ x.J)
    {L δ : ℝ} (hL : 0 < L) (hδ : δ ≤ x.β / 2)
    (hscale : ∀ e ∈ F, L ≤ x.w e ∧ x.w e < 2 * L)
    {r : ℕ} (hr : 1 ≤ r) (rep : Fin r → V) (hc : x.Covered adj F rep (δ * L)) :
    (F.card : ℝ) ≤ 2 * density x.ε * r := by
  obtain ⟨k, hk, hk'⟩ := exists_mem_Ico_zpow hL (by norm_num : (1 : ℝ) < 2)
  rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one] at hk'
  let l := (2 : ℝ) ^ k
  change l ≤ L at hk
  change L < l * 2 at hk'
  have hl : 0 < l := by unfold l; positivity
  have hβ := div_pos (pow_pos h.ε_pos 3) (mul_pos (by norm_num : (0 : ℝ) < 2048) h.A_pos)
  change 0 < x.β at hβ
  have hrad : δ * L ≤ x.β * l := by
    linarith only [mul_le_mul_of_nonneg_right hδ hL.le, mul_le_mul_of_nonneg_left hk'.le hβ.le]
  have hcover {G : Finset E} (hG : G ⊆ F) {t : ℝ} (ht : l ≤ t) : x.Covered adj G rep (x.β * t) := by
    intro e he a ha
    obtain ⟨i, len, hw, hr'⟩ := hc e (hG he) a ha
    exact ⟨i, len, hw, hr'.trans (hrad.trans (mul_le_mul_of_nonneg_left ht hβ.le))⟩
  let lo := F.filter fun e => x.w e < 2 * l
  let hi := F.filter fun e => ¬ x.w e < 2 * l
  have hsub₁ : lo ⊆ F := Finset.filter_subset _ _
  have hsub₂ : hi ⊆ F := Finset.filter_subset _ _
  have hlo := h.clusters hK (hsub₁.trans hF) hl ⟨k, rfl⟩
    (fun e he => ⟨hk.trans (hscale e (hsub₁ he)).1, (Finset.mem_filter.mp he).2⟩)
    hr rep (hcover hsub₁ le_rfl)
  have hhi := h.clusters hK (hsub₂.trans hF) (show 0 < 2 * l by positivity)
    ⟨k+1, by rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_comm]⟩
    (fun e he => ⟨not_lt.mp (Finset.mem_filter.mp he).2, by linarith [(hscale e (hsub₂ he)).2]⟩)
    hr rep (hcover hsub₂ (by linarith))
  have hcard : (lo.card : ℝ) + hi.card = F.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := F) (p := fun e => x.w e < 2 * l)
  unfold density
  linarith only [hlo, hhi, hcard]

/-- Source path segments are numbered by their initial vertices. If two of these
vertices are assigned to the same cluster then its diameter is at least ξ, since
every edge of the subdivided graph has length at least ξ. -/
def SparseOracle (x : Data V E) (adj : V → V → Prop) (ξ δ χ : ℝ) : Prop :=
  ∀ (L : ℝ), 0 < L → ∀ r : ℕ, 1 ≤ r → ∀ (rep : Fin r → V) (F : Finset E), F ⊆ x.J →
    (∀ e ∈ F, L ≤ x.w e ∧ x.w e < 2 * L) → x.Covered adj F rep (δ * L) →
    ∀ (P : Finset ℕ) (len : ℕ → ℝ) (site : ℕ → Fin r),
      (∀ i ∈ P, L ≤ len i ∧ len i < 2 * L ∧ len i ≤ 2 * ξ) →
      (∀ i ∈ P, ∀ j ∈ P, site i = site j → i ≠ j → ξ ≤ δ * L) →
        (∑ e ∈ F, x.w e) + (∑ i ∈ P, len i) ≤ χ * r * L

/-- Return every source edge. The two bins bound the chord weight, and the
presence of any source path segment makes the clusters singletons. -/
theorem Feasible.sparse_oracle (h : x.Feasible) (hK : x.Kernels p) (adj : V → V → Prop)
    {ξ δ : ℝ} (hδ : δ ≤ x.β / 2) (hδ' : δ < 1 / 2) :
    x.SparseOracle adj ξ δ (4 * density x.ε + 2) := by
  intro L hL r hr rep F hF hbin hc P len site hseg hdist
  have hchords := h.two_bins hK hF hL hδ hbin hr rep hc
  have hinj : Set.InjOn site ↑P := by
    intro i hi j hj heq
    by_contra hne
    have hsep := hdist i hi j hj heq hne
    linarith only [hsep, (hseg i hi).1, (hseg i hi).2.2, mul_lt_mul_of_pos_right hδ' hL]
  have hcard : P.card ≤ r := by
    simpa using (Finset.card_le_univ (P.image site)).trans_eq
      (Fintype.card_fin r) |>.trans' (Finset.card_image_of_injOn hinj).symm.le
  have hf := Finset.sum_le_card_nsmul F x.w (2 * L) (fun e he => (hbin e he).2.le)
  have hp := Finset.sum_le_card_nsmul P len (2 * L) (fun i hi => (hseg i hi).2.1.le)
  rw [nsmul_eq_mul] at hf hp
  linarith only [hf, hp, mul_le_mul_of_nonneg_right hchords hL.le,
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard : (P.card : ℝ) ≤ r) hL.le]

end Oracle

section Spanner

variable [Fintype V]

abbrev Order (V : Type*) [Fintype V] := V ≃ Fin (Fintype.card V)

def consecutive (ord : Order V) (a b : V) : Prop :=
  (ord a).val + 1 = (ord b).val ∨ (ord b).val + 1 = (ord a).val

/-- Each path edge is charged once, in increasing order of position. -/
def pathWeight (x : Data V E) (ord : Order V) : ℝ :=
  ∑ a, ∑ b, if (ord a).val + 1 = (ord b).val then x.N a b else 0

theorem Relaxed.path_nonneg (h : x.Relaxed) (ord : Order V) : 0 ≤ x.pathWeight ord := by
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
  split
  · exact h.N_nonneg _ _
  · exact le_rfl

/-- The explicit form of the cited spanner estimate with constants D and d. -/
def lightness (D : ℝ) (d : ℕ) (χ ζ : ℝ) : ℝ :=
  D * (χ / ζ + 1 / ζ^2) * Real.log (2 / ζ) ^ d

/-- The input from Le–Solomon, Definition 1.9 and Theorem 1.10(2),
specialized to the zero-link contraction and path subdivision. The input also
includes the graph translation taking the source clusters back to old positions,
and lifting spanner walks to the original path. The sparse-oracle estimate itself
is verified above; the set T here records only the chords of the spanner. -/
def SpannerAt (x : Data V E) (ord : Order V) (D : ℝ) (d : ℕ) : Prop :=
  x.J.Nonempty → (∀ e ∈ x.J, 0 < x.w e) → (∀ a b, 0 ≤ x.N a b) →
  (∀ a b, x.N a b = x.N b a) → x.Clean (consecutive ord) →
  ∀ ξ, x.SmallScale ξ →
    (∀ a b, 0 < x.N a b → ∃ k : ℕ, 2 < k ∧ ξ ≤ x.N a b / k ∧
      x.N a b / k ≤ 2 * ξ ∧ (k : ℝ) * (x.N a b / k) = x.N a b) →
  ∀ ζ χ, 0 < ζ → D * ζ < 1 / 2 → 1 ≤ χ →
    x.SparseOracle (consecutive ord) ξ (D * ζ) χ →
    ∃ T ⊆ x.J, (∑ e ∈ T, x.w e) ≤ lightness D d χ ζ * x.pathWeight ord ∧
      ∀ e ∈ x.J, ∃ len, x.Walk (consecutive ord) (· ∈ T) (x.left e) (x.right e) len ∧
        len ≤ (1 + D * ζ) * x.w e

def accuracy (D ε : ℝ) : ℝ := ε^5 / (16384 * D)

omit [Fintype V] in
theorem Relaxed.accuracy_bounds (h : x.Relaxed) {D : ℝ} (hD : 1 ≤ D) :
    0 < accuracy D x.ε ∧ D * accuracy D x.ε ≤ x.β / 2 ∧
      D * accuracy D x.ε < 1 / 2 ∧ D * accuracy D x.ε < x.κ / 20 := by
  have hD' : 0 < D := by linarith
  have hε := h.ε_pos
  have he : x.ε ≤ 1 := by linarith [h.ε_le]
  have heq : D * accuracy D x.ε = x.β / 2 := by unfold accuracy β A; field_simp; ring
  have hlt : D * accuracy D x.ε < x.κ / 20 := by
    unfold accuracy κ A
    field_simp
    linarith
  exact ⟨by unfold accuracy; positivity, heq.le, by linarith [h.κ_le], hlt⟩

omit [Fintype V] in
/-- A stretch bound strictly below the indispensable-edge threshold forces the
spanner to contain every selected chord. -/
theorem Feasible.spanner_contains (h : x.Feasible) {T : Finset E} {adj : V → V → Prop} {α : ℝ}
    (hα : α < x.κ / 20)
    (hst : ∀ e ∈ x.J, ∃ len, x.Walk adj (· ∈ T) (x.left e) (x.right e) len ∧
      len ≤ (1 + α) * x.w e) : x.J ⊆ T := by
  intro e he
  by_contra hmiss
  obtain ⟨len, P, hlen⟩ := hst e he
  have hge := h.essential he (P.mono (fun f hf heq => hmiss (heq.symm ▸ hf)))
  linarith only [hlen, hge, mul_lt_mul_of_pos_right hα (h.w_pos he)]

/-- Apply the oracle and recover the bound on the full weight of the colour class. -/
theorem Feasible.total_weight [DecidableEq E] (h : x.Feasible) {p : E → ℝ} (hk : x.Kernels p)
    {ord : Order V} {D : ℝ} {d : ℕ} (hD : 1 ≤ D) (hls : x.SpannerAt ord D d) :
    (∑ e ∈ x.J, x.w e) ≤
      lightness D d (4 * density x.ε + 2) (accuracy D x.ε) * x.pathWeight ord := by
  obtain ⟨ha, hb, hc, hlt⟩ := h.accuracy_bounds hD
  have hε := h.ε_pos
  have hD' : 0 < D := by linarith
  have hχ : 1 ≤ 4 * density x.ε + 2 := by
    have hlog := Real.log_nonneg (show 1 ≤ 2 / x.ε by
      rw [le_div_iff₀ hε]; linarith [h.ε_le])
    have hd : 0 ≤ density x.ε := by unfold density; positivity
    linarith
  rcases x.J.eq_empty_or_nonempty with hJ | hJ
  · rw [hJ, Finset.sum_empty]
    have hlog := Real.log_nonneg (show 1 ≤ 2 / accuracy D x.ε by
      rw [le_div_iff₀ ha]; nlinarith)
    have hχ' : 0 < 4 * density x.ε + 2 := by linarith
    have := h.path_nonneg ord
    unfold lightness
    positivity
  obtain ⟨ξ, hξ⟩ := h.exists_scale hJ
  have horacle := h.sparse_oracle hk (consecutive ord) (ξ := ξ) hb hc
  obtain ⟨T, hsub, hweight, hst⟩ := hls hJ (fun _ he => h.w_pos he) h.N_nonneg h.N_symm
    (h.clean _) ξ hξ (fun a b hab => ⟨_, subdivision hξ.1 (hξ.2.2 a b hab)⟩)
    _ _ ha hc hχ horacle
  rw [Finset.Subset.antisymm (h.spanner_contains hlt hst) hsub]
  exact hweight

end Spanner

section Uniformity

/-- Absorb a fixed power of the logarithm by one power of t = 1/ε. -/
private def logCost (a : ℝ) (n : ℕ) : ℝ := 5^n * n.factorial * (2*a)

private theorem log_power_bound {a t : ℝ} (ha : 1 ≤ a) (ht : 1 ≤ t) (n : ℕ) :
    Real.log (2*a*t^5)^n ≤ logCost a n * t := by
  have ha' : 1 ≤ 2*a := by linarith
  have ht' : 0 < t := by linarith
  have ha0 : 0 < a := by linarith
  have h1 := one_le_mul_of_one_le_of_one_le ha' ht
  have h2 := one_le_mul_of_one_le_of_one_le ha' (one_le_pow₀ (n := 5) ht)
  have hl : Real.log (2*a*t^5) ≤ 5 * Real.log (2*a*t) := by
    have harg : 2*a*t^5 ≤ (2*a*t)^5 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ ha' (by decide : 5 ≠ 0)) (by positivity)
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by positivity) harg
  have hpow := Real.pow_div_factorial_le_exp _ (Real.log_nonneg h1) n
  rw [Real.exp_log (by positivity)] at hpow
  calc
    _ ≤ (5 * Real.log (2*a*t))^n := pow_le_pow_left₀ (Real.log_nonneg h2) hl n
    _ = 5^n * Real.log (2*a*t)^n := mul_pow _ _ _
    _ ≤ 5^n * ((2*a*t) * n.factorial) := mul_le_mul_of_nonneg_left
      ((div_le_iff₀ (by positivity : (0:ℝ) < n.factorial)).mp hpow) (by positivity)
    _ = _ := by unfold logCost; ring

/-- The lightness bound is O(ε⁻¹⁴) for constants independent of the input. -/
theorem uniform_lightness {D : ℝ} (d : ℕ) (hD : 1 ≤ D) :
    ∃ B : ℝ, 0 < B ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      lightness D d (4 * density ε + 2) (accuracy D ε) ≤ B * (ε^14)⁻¹ := by
  let a := 16384 * D
  have ha : 1 ≤ a := by unfold a; linarith
  have ha0 : 0 < a := by linarith
  have hD0 : 0 < D := by linarith
  refine ⟨D * (983040 * a * logCost a (d+1) + (2*a + a^2) * logCost a d),
    by unfold logCost; positivity, ?_⟩
  intro ε hε hε'
  let t := ε⁻¹
  have ht : 1 ≤ t := (one_le_inv₀ hε).mpr hε'
  have ht0 : 0 < t := by linarith
  let L := Real.log (2*a*t^5)
  have horder : Real.log (2*t) ≤ L := by
    apply Real.log_le_log (by positivity)
    exact mul_le_mul (by linarith) (le_self_pow₀ ht (by decide : 5 ≠ 0)) ht0.le (by positivity)
  have hL : 0 ≤ L := (Real.log_nonneg (by linarith : 1 ≤ 2*t)).trans horder
  have hcharge : Real.log (2*t) * L^d ≤ logCost a (d+1) * t := by
    refine (mul_le_mul_of_nonneg_right horder (pow_nonneg hL d)).trans ?_
    rw [← pow_succ']
    exact log_power_bound ha ht _
  have hlower : 2*a*t^5 + a^2*t^10 ≤ (2*a + a^2) * t^13 := by
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ ht (by decide : 5 ≤ 13)) (by positivity))
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by decide : 10 ≤ 13)) (by positivity))
  have hinv : (accuracy D ε)⁻¹ = a * t^5 := by unfold accuracy a t; field_simp
  have hh : 2 / accuracy D ε = 2*a*t^5 := by rw [div_eq_mul_inv, hinv]; ring
  calc
    _ = D * (983040 * a * t^13 * (Real.log (2*t) * L^d) + (2*a*t^5 + a^2*t^10) * L^d) := by
      unfold lightness density
      rw [hh, div_eq_mul_inv _ (accuracy D ε), one_div, ← inv_pow, ← inv_pow, hinv,
        div_eq_mul_inv (2:ℝ) ε]
      change D * ((4 * (245760 * t^8 * Real.log (2*t)) + 2) * (a*t^5) + (a*t^5)^2) * L^d = _
      ring
    _ ≤ D * (983040 * a * t^13 * (logCost a (d+1) * t) +
        ((2*a + a^2) * t^13) * (logCost a d * t)) := by
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left hcharge (by positivity))
        (mul_le_mul hlower (log_power_bound ha ht d) (by positivity) (by positivity))) hD0.le
    _ = _ := by rw [← inv_pow]; unfold t; ring

end Uniformity

section Payoff

variable [Fintype V] [DecidableEq E] {p : E → ℝ}

def gain (x : Data V E) (e : E) : ℝ := x.s e - (1/2 + x.ε) * x.n e

/-- Before colouring, J consists of *all* useful symbols. Data fields for a
useful symbol are restricted to its selected grid row. -/
structure RootPoint (x : Data V E) (p : E → ℝ) : Prop extends x.Relaxed where
  kernel : x.Kernels p
  normalized : ∑ e, p e = 1
  prize : ∀ e, 0 ≤ p e
  score : ∀ e, x.s e ≤ x.n e
  allUseful : ∀ e, 0 < x.gain e → p e ≤ x.A * x.n e → e ∈ x.J

def objective (x : Data V E) (ord : Order V) (Λ : ℕ) : ℝ :=
  (∑ e, x.s e) - (1/2 + x.ε) * (∑ e, x.n e) - Λ * (x.ε ^ 20)⁻¹ * x.pathWeight ord

omit [Fintype V] in
/-- Positive gains missed by the useful set cost at most 1/A in total. -/
theorem RootPoint.sum_gain (h : x.RootPoint p) :
    ∑ e, x.gain e ≤ (∑ e ∈ x.J, x.n e) + 1 / x.A := by
  have hA := h.A_pos
  have hs (e : E) : x.gain e ≤ x.n e := by
    have hh := mul_nonneg (show 0 ≤ 1/2 + x.ε by linarith [h.ε_pos])
      (show 0 ≤ x.n e from h.N_nonneg _ _)
    unfold gain
    linarith only [hh, h.score e]
  calc
    _ ≤ ∑ e, ((if e ∈ x.J then x.n e else 0) + p e / x.A) := by
      apply Finset.sum_le_sum
      intro e _
      have hp := div_nonneg (h.prize e) hA.le
      split
      · exact (hs e).trans (le_add_of_nonneg_right hp)
      · rename_i hmiss
        rw [zero_add]
        rcases le_or_gt (x.gain e) 0 with hle | hgt
        · exact hle.trans hp
        have hut := lt_of_not_ge (fun hp' => hmiss (h.allUseful e hgt hp'))
        exact (hs e).trans ((le_div_iff₀ hA).mpr (by linarith))
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_div, h.normalized, ← Finset.sum_filter]
      simp

/-- Combine the heaviest class with the spanner, keeping all coefficients explicit. -/
theorem RootPoint.payoff (h : x.RootPoint p) (ord : Order V) {D B : ℝ} {d : ℕ}
    (hD : 1 ≤ D) (hB : 0 < B)
    (hlight : lightness D d (4 * density x.ε + 2) (accuracy D x.ε) ≤ B * (x.ε^14)⁻¹)
    (hls : ∀ J ⊆ x.J, (x.restrict J).SpannerAt ord D d)
    {Λ : ℕ} (hΛ : 130 * B ≤ Λ) :
    x.objective ord Λ ≤ x.ε^2 / 4 := by
  obtain ⟨J, hJ, hF, hj⟩ := h.heaviest
  have hε := h.ε_pos
  have he1 : x.ε ≤ 1 := by linarith [h.ε_le]
  have hA := h.A_pos
  have hpath := h.path_nonneg ord
  have hw := hF.total_weight (h.kernel.restrict hJ) hD (hls J hJ)
  have hclass : ∑ e ∈ J, x.n e ≤ 2 * (B * (x.ε^14)⁻¹) * x.pathWeight ord := by
    calc
      _ ≤ ∑ e ∈ J, 2 * x.w e := by
        exact Finset.sum_le_sum fun e he => by linarith only [(h.weight_bounds (hJ he)).1]
      _ = 2 * ∑ e ∈ J, x.w e := (Finset.mul_sum ..).symm
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hw.trans (mul_le_mul_of_nonneg_right hlight hpath))
          (by norm_num)
  have hcoef : (1 + 16 * x.A / x.ε^2) * (2 * (B * (x.ε^14)⁻¹)) ≤ Λ * (x.ε^20)⁻¹ := by
    calc
      _ = B * (2 * x.ε^6 + 128 * x.ε^2) * (x.ε^20)⁻¹ := by unfold A; field_simp; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        refine le_trans ?_ hΛ
        have hsmall : 2 * x.ε^6 + 128 * x.ε^2 ≤ 130 := by
          linarith only [pow_le_one₀ (n := 6) hε.le he1, pow_le_one₀ (n := 2) hε.le he1]
        rw [mul_comm 130]
        exact mul_le_mul_of_nonneg_left hsmall hB.le
  have htotal : (∑ e ∈ x.J, x.n e) ≤ Λ * (x.ε^20)⁻¹ * x.pathWeight ord := by
    refine hj.trans ((mul_le_mul_of_nonneg_left hclass (by positivity)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcoef hpath
  have hg := h.sum_gain
  simp only [gain, Finset.sum_sub_distrib, ← Finset.mul_sum] at hg
  have hA' : 1 / x.A = x.ε^2 / 4 := by unfold A; field_simp
  unfold objective
  linarith only [htotal, hg, hA']

end Payoff

end ThinTrees.Chords.Data
