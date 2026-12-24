module

public import ThinTrees.MarkedSelect

@[expose] public section

/-! # Assigning the intersections of selected balls to groups -/

noncomputable section

namespace ThinTrees.Marked.Instance.Groups
variable {I F V : Type} [Fintype I] [DecidableEq I] [DecidableEq F] {M : Instance I F V}
  {G : Groups M} {n : ℕ} {S T : Finset I}

def key (G : Groups M) (i : I) := (M.color i, G.R i)

/-- Represent an arbitrary point on the metric graph by its distances p to
the original vertices. -/
structure Point (M : Instance I F V) (p : V → ℝ) : Prop where
  sum (u v : V) : M.d u v ≤ p u + p v
  lip (u v : V) : p u ≤ p v + M.d u v

namespace Batch

variable (B : Batch G n S)

def Eligible (T : Finset I) (q : F × ℝ) (i : I) : Prop :=
  i ∈ T ∧ q.2 < 64*M.r i ∧ ∃ j ∈ T, G.key j = q ∧ M.d (M.x i) (M.x j) ≤ B.buffer i

def Owns (T : Finset I) (q : F × ℝ) (i : I) : Prop :=
  B.Eligible T q i ∧ ∀ k, B.Eligible T q k → M.r i ≤ M.r k

open scoped Classical in
def assigned (T : Finset I) (i : I) : Finset (F × ℝ) :=
  (T.image G.key).filter fun q => B.Owns T q i

theorem same_group (h : M.Geometry) (ht : B.Chosen T) {i j : I} (hi : i ∈ T) (hj : j ∈ T)
    (he : G.key i = G.key j) : M.d (M.x i) (M.x j) ≤ 2*G.R i := by
  obtain ⟨hc, hr⟩ := Prod.mk.inj he
  have hjt := G.in_top (B.sub (ht.1 hj))
  rw [← hc] at hjt
  linarith only [hr, G.close h (G.in_top (B.sub (ht.1 hi))) hjt]

/-- Two eligible targets at the same radius would violate the 900r separation. -/
theorem unique (h : M.Geometry) (ht : B.Chosen T) {q : F × ℝ} {i j : I}
    (hi : B.Eligible T q i) (hj : B.Eligible T q j) (he : M.r i = M.r j) : i = j := by
  obtain ⟨hit, hr, a, ha, hqa, hda⟩ := hi
  obtain ⟨hjt, _, b, hb, hqb, hdb⟩ := hj
  have hclose := B.same_group h ht ha hb (hqa.trans hqb.symm)
  have hra : G.R a = q.2 := congrArg Prod.snd hqa
  have hd := h.tri (M.x i) (M.x a) (M.x j)
  have hd' := h.tri (M.x a) (M.x b) (M.x j)
  rw [h.symm (M.x b) (M.x j)] at hd'
  by_contra hne
  linarith only [h.separated i j hne he, h.r_pos i, he, hr, hra, hd, hd', hclose,
    hda, hdb, B.buffer_le h (ht.1 hit), B.buffer_le h (ht.1 hjt)]

theorem unique_owner (h : M.Geometry) (ht : B.Chosen T) {q : F × ℝ} {i j : I}
    (hi : q ∈ B.assigned T i) (hj : q ∈ B.assigned T j) : i = j := by
  classical
  obtain ⟨h₁, h₂⟩ := (Finset.mem_filter.mp hi).2
  obtain ⟨h₃, h₄⟩ := (Finset.mem_filter.mp hj).2
  exact B.unique h ht h₁ h₃ (le_antisymm (h₂ _ h₃) (h₄ _ h₁))

/-- Each overlap with a smaller chosen ball has a witness in a group owned
by i. Choosing a maximal radius with the maintained invariant expresses the
strictly increasing chain argument without recursion on real numbers. -/
theorem overlap (h : M.Geometry) (ht : B.Chosen T) {p : V → ℝ} (hp : Point M p)
    {i j : I} (hi : i ∈ T) (hj : j ∈ T) (hi' : p (M.x i) ≤ B.radius i)
    (hj' : p (M.x j) ≤ B.radius j) (hlt : M.r j < M.r i) :
    ∃ u ∈ T, G.key u ∈ B.assigned T i ∧ p (M.x u) ≤ 140 * M.r u := by
  classical
  let U := T.filter fun u => M.r u < M.r i ∧ p (M.x u) ≤ 140 * M.r u
  have hjU : j ∈ U := Finset.mem_filter.mpr ⟨hj, hlt, by
    linarith only [hj', B.radius_le h (ht.1 hj), h.r_pos j]⟩
  obtain ⟨u, hu, hmax⟩ := U.exists_max_image M.r ⟨j, hjU⟩
  obtain ⟨huT, hsmall, hnear⟩ := Finset.mem_filter.mp hu
  have hgap := (B.gap i (ht.1 hi) u (ht.1 huT) hsmall).1
  have hbuf : M.d (M.x i) (M.x u) ≤ B.buffer i := by
    unfold buffer
    linarith only [hp.sum (M.x i) (M.x u), hi', hnear, hgap]
  have hr : G.R u < 64*M.r i := lt_of_not_ge fun hr' =>
    ht.2 i hi u huT ⟨hsmall, hbuf, hr'⟩
  refine ⟨u, huT, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ huT,
    ⟨hi, hr, u, huT, rfl, hbuf⟩, ?_⟩, hnear⟩
  intro k hk
  by_contra! hlt'
  obtain ⟨hkT, hR, a, ha, hka, hda⟩ := hk
  change G.R u < 64 * M.r k at hR
  have huR := G.R_large (B.sub (ht.1 huT))
  have huk : M.r u < M.r k := by linarith only [hR, huR, h.r_pos u]
  have hstep := (B.gap k (ht.1 hkT) u (ht.1 huT) huk).2.1
  have hclose := B.same_group h ht huT ha hka.symm
  have hnear' : p (M.x k) ≤ 140 * M.r k := by
    have htri := h.tri (M.x k) (M.x a) (M.x u)
    rw [h.symm (M.x a) (M.x u)] at htri
    linarith only [hp.lip (M.x k) (M.x u), hnear, hstep, hclose, htri, hda, hR,
      B.buffer_le h (ht.1 hkT), h.r_pos k]
  exact huk.not_ge (hmax k (Finset.mem_filter.mpr ⟨hkT, hlt', hnear'⟩))

open scoped Classical in
def representative (G : Groups M) (T : Finset I) (i : I) (q : F × ℝ) : I :=
  if h : ∃ j ∈ T, G.key j = q then h.choose else i

def excluded (G : Groups M) (T : Finset I) (i : I) (q : F × ℝ) : Set ℝ :=
  let a := M.d (M.x i) (M.x (representative G T i q))
  Set.Icc (a - 4*q.2) (a + 4*q.2)

def active (T : Finset I) (i : I) : Set ℝ :=
  Set.Icc (B.u i) (B.radius i) \ ⋃ q ∈ B.assigned T i, excluded G T i q

theorem no_overlap (h : M.Geometry) (ht : B.Chosen T) {p : V → ℝ} (hp : Point M p)
    {i j : I} (hi : i ∈ T) (hj : j ∈ T) (hi' : p (M.x i) ∈ B.active T i)
    (hj' : p (M.x j) ≤ B.radius j) (hlt : M.r j < M.r i) : False := by
  obtain ⟨u, hu, hown, hnear⟩ := B.overlap h ht hp hi hj hi'.1.2 hj' hlt
  let v := representative G T i (G.key u)
  have hv : v ∈ T ∧ G.key v = G.key u := by
    have he : ∃ j ∈ T, G.key j = G.key u := ⟨u, hu, rfl⟩
    unfold v representative
    rw [dite_eq_left he]
    exact he.choose_spec
  have hdist := B.same_group h ht hu hv.1 hv.2.symm
  have hpv : p (M.x v) ≤ 4 * G.R u := by
    have hli := hp.lip (M.x v) (M.x u)
    rw [h.symm] at hli
    linarith only [hnear, hdist, hli, G.R_large (B.sub (ht.1 hu)), h.r_pos u]
  apply hi'.2
  refine Set.mem_iUnion₂.mpr ⟨G.key u, hown, ?_⟩
  change p (M.x i) ∈ Set.Icc (M.d (M.x i) (M.x v) - 4 * G.R u)
    (M.d (M.x i) (M.x v) + 4 * G.R u)
  exact ⟨by linarith [hp.sum (M.x i) (M.x v)], by linarith [hp.lip (M.x i) (M.x v)]⟩

/-- The active radii cannot use the same point of any copy interval twice. -/
theorem active_unique (h : M.Geometry) (ht : B.Chosen T) {p : V → ℝ} (hp : Point M p)
    {i j : I} (hi : i ∈ T) (hj : j ∈ T) (hi' : p (M.x i) ∈ B.active T i)
    (hj' : p (M.x j) ∈ B.active T j) : i = j := by
  rcases lt_trichotomy (M.r i) (M.r j) with hlt | he | hgt
  · exact (B.no_overlap h ht hp hj hi hj' hi'.1.2 hlt).elim
  · by_contra hne
    linarith only [h.separated i j hne he, he, hp.sum (M.x i) (M.x j), hi'.1.2,
      hj'.1.2, B.radius_le h (ht.1 hi), B.radius_le h (ht.1 hj), h.r_pos i]
  · exact (B.no_overlap h ht hp hi hj hi' hj'.1.2 hgt).elim

end Batch
end ThinTrees.Marked.Instance.Groups
