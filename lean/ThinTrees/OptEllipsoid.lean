module

public import ThinTrees.OptOrdered
public import ThinTrees.OptEstimator

@[expose] public section

/-!
# Approximation on rational data in Lemma 3.6

`GLS` records the external central-cut ellipsoid guarantee used in this step.
The program-specific oracle, radii, mixing error and bisection tolerances are
proved here and in the imported files. The runtime of rational ellipsoid updates
and of integer submodular minimization is not formalized.
-/

noncomputable section
namespace ThinTrees.Midpoint.Program

open ThinTrees.Optimization

variable {E G B : Type*} [DecidableEq E] [Fintype E] [Fintype B]
  {P : Program (E × Bool) E G B} {σ : E → ℝ} {U : Finset E}
  {X : Point (E × Bool) E G B}

/-- A coordinate retained after the affine substitutions. Allowing all the
original coordinates gives a bound independent of the order of elimination. -/
def Coordinate (X : Point (E × Bool) E G B) (v : ℝ) : Prop :=
  (∃ i j, v = X.N i j) ∨ (∃ e, v = X.s e) ∨ (∃ a, v = X.u a) ∨
  (∃ a, v = X.c a) ∨ (∃ a i j, v = X.D a i j) ∨ (∃ a e, v = X.r a e) ∨
  (∃ b i j, v = X.K b i j) ∨ (∃ b e, v = X.z b e)

def Bounded (P : Program (E × Bool) E G B) (X : Point (E × Bool) E G B) : Prop :=
  ∀ (d : ℕ) (x : Fin d → ℝ), (∀ i, Coordinate X (x i)) →
    ∑ i, (x i)^2 ≤ (10 * P.A * (1 + d))^2

omit [DecidableEq E] [Fintype E] [Fintype B] in
theorem Outer.entry (h : P.Outer X) (hA : 4 ≤ P.A) {v : ℝ} (hc : Coordinate X v) :
    |v| ≤ 10 * P.A := by
  obtain ⟨hn,hs,hu,ht,hd,hr,hk,hz⟩ := h
  rcases hc with ⟨i,j,rfl⟩ | ⟨e,rfl⟩ | ⟨a,rfl⟩ | ⟨a,rfl⟩ | ⟨a,i,j,rfl⟩ |
    ⟨a,e,rfl⟩ | ⟨b,i,j,rfl⟩ | ⟨b,e,rfl⟩
  · rw [abs_of_nonneg (hn i j).1]; linarith [(hn i j).2]
  · rw [abs_of_nonneg (hs e).1]; linarith [(hs e).2]
  · rw [abs_of_nonneg (hu a).1]; linarith [(hu a).2]
  · rw [abs_of_nonneg (ht a).1]; linarith [(ht a).2]
  · rw [abs_of_nonneg (hd a i j).1]; linarith [(hd a i j).2,(hn i j).2]
  · linarith [hr a e]
  · linarith [hk b i j]
  · linarith [hz b e]

omit [Fintype B] in
theorem Data.bounded (h : P.Data σ) (hx : P.Feasible σ U X) : P.Bounded X := by
  intro d x hc
  have hA := P.A_pos
  calc
    _ ≤ ∑ _ : Fin d, (10 * P.A)^2 := by
      apply Finset.sum_le_sum
      intro i _
      apply sq_le_sq.mpr
      rw [abs_of_pos (by positivity : 0 < 10 * P.A)]
      exact (hx.outer h).entry h.four_le (hc i)
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow (10 * P.A),
        mul_comm (d:ℝ)]
      exact mul_le_mul_of_nonneg_left (by nlinarith [Nat.cast_nonneg (α := ℝ) d]) (sq_nonneg _)

/-- Postcondition of the rational central-cut ellipsoid algorithm. Its arguments
are the threshold β, entropy tolerance ω and target radius r, in that order.
The volume stop certifies that no ball of that radius fits in the exact
threshold set. -/
def GLS (P : Program (E × Bool) E G B) (σ : E → ℝ) (U : Finset E)
    (run : ℚ → ℚ → ℚ → Bool) : Prop :=
  ∀ β ω r : ℚ, 0 < ω → ω < 1 → 0 < r →
    (∀ X, P.Feasible σ U X → P.Bounded X) →
    (∀ X, P.Slice σ U X → RationalBins X → P.Reply σ U β ω X) →
    if run β ω r then P.Accepted σ U β ω else ¬P.ThresholdBall σ U β r

/-- The rational parameter choices and outer loop. -/
def optimize (run : ℚ → ℚ → ℚ → Bool) (M r ν : ℚ) : ℚ :=
  bisect (fun β => run β (ν/(32*M)) (ν/(16*M)*r)) M ν

theorem Data.optimize_correct (hd : P.Data σ)
    {minimize : (Finset E → ℤ) → Finset E} (hmin : Minimizer E minimize)
    {run : ℚ → ℚ → ℚ → Bool} (hgls : P.GLS σ U run)
    {M r ν : ℚ} (hm : P.M ≤ M) (hr : (r:ℝ) = P.radius) (hv : 0 < ν) (hu : ν < 1) :
    |(optimize run M r ν : ℝ) - P.value σ U| ≤ ν := by
  have hm₁ : 1 ≤ M := by exact_mod_cast (one_le_M.trans hm : (1:ℝ) ≤ M)
  have hm₀ : 0 < M := by linarith
  have hr₀ : 0 < r := by exact_mod_cast (show (0:ℝ) < r by rw [hr]; exact hd.radius_pos)
  have hω : 0 < ν / (32 * M) := by positivity
  have hω' : ν / (32 * M) < 1 := by rw [div_lt_one (by positivity)]; linarith
  unfold optimize
  apply hd.estimate hm hv hu
  intro β
  have hq := hgls β (ν/(32*M)) (ν/(16*M)*r) hω hω' (by positivity)
    (fun _ hx => hd.bounded hx) (fun _ hs hrat => hd.ordered_separation hmin hω hs hrat)
  push_cast at hq
  rw [hr] at hq
  exact hq

omit [DecidableEq E] in
/-- The inward radius is one of finitely many explicit rational candidates. -/
theorem rational_radius (hp : ∀ e, ∃ p : ℚ, (p:ℝ) = P.p e)
    (ht : ∀ b, ∃ t : ℚ, (t:ℝ) = P.t b) : ∃ r : ℚ, (r:ℝ) = P.radius := by
  classical
  have h : P.radius ∈ P.radii := Finset.min'_mem _ _
  simp only [radii, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at h
  rcases h with he | ⟨e,_,he⟩ | ⟨b,_,he⟩
  · refine ⟨1/(1000 * (1 + Fintype.card (E × Bool) + 2 * Fintype.card E : ℚ)^2), ?_⟩
    push_cast
    exact he.symm
  · obtain ⟨p,hp⟩ := hp e
    refine ⟨p/64, ?_⟩
    push_cast
    rw [hp, he]
  · obtain ⟨t,ht⟩ := ht b
    refine ⟨(min 1 t / 8) / (4 * Fintype.card (E × Bool) + 4), ?_⟩
    push_cast
    rw [ht]
    exact he

omit [DecidableEq E] [Fintype B] in
theorem rational_M (hc : ∃ c : ℚ, (c:ℝ) = P.C) : ∃ m : ℚ, (m:ℝ) = P.M := by
  obtain ⟨c,hc⟩ := hc
  refine ⟨1 + 3 * Fintype.card E + 2 * c * P.path.card, ?_⟩
  push_cast
  rw [hc]
  rfl

/-- Lemma 3.6 with the two named external algorithm interfaces. -/
theorem Data.opt (hd : P.Data σ)
    {minimize : (Finset E → ℤ) → Finset E} (hmin : Minimizer E minimize)
    {run : ℚ → ℚ → ℚ → Bool} (hgls : P.GLS σ U run)
    (hp : ∀ e, ∃ p : ℚ, (p:ℝ) = P.p e) (ht : ∀ b, ∃ t : ℚ, (t:ℝ) = P.t b)
    (hc : ∃ c : ℚ, (c:ℝ) = P.C) (δ : ℚ) (hδ : 0 < δ) :
    ∃ M r : ℚ, (M:ℝ) = P.M ∧ (r:ℝ) = P.radius ∧
      |(optimize run M r (min δ (1/2)) : ℝ) - P.value σ U| ≤ δ := by
  obtain ⟨M,hM⟩ := rational_M hc
  obtain ⟨r,hr⟩ := rational_radius hp ht
  refine ⟨M,r,hM,hr,?_⟩
  apply (hd.optimize_correct hmin hgls hM.ge hr (by positivity : 0 < min δ (1/2))
    ((min_le_right _ _).trans_lt (by norm_num))).trans
  exact_mod_cast min_le_left δ (1/2)

end ThinTrees.Midpoint.Program
