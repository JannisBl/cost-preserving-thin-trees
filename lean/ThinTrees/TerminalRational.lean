module

public import ThinTrees.TerminalDKV

@[expose] public section

/-! # Existence of rational approximate solutions to the deletion SDP

The promised inner ball gives nonempty interior after the fixed zero
coordinates are substituted. Convexity then lets us approach the optimum
through interior points. Rational coordinates are dense there. This is an
existence proof by classical choice and gives no running-time bound.
-/

noncomputable section
namespace ThinTrees.Midpoint.SDP

variable {V E G B : Type*}

/-- Coordinates before forcing inactive deletions and repeated-index
triangle multipliers to vanish. -/
private abbrev Coords (V E : Type*) (K : Type*) := (E → K) × (Triple V → K)

private def liftQ (x : Coords V E ℚ) : Coords V E ℝ :=
  (fun e => (x.1 e:ℝ), fun t => (x.2 t:ℝ))

private theorem dense_liftQ : DenseRange (liftQ (V := V) (E := E)) := by
  have hd : DenseRange (fun u : E → ℚ => fun e => (u e:ℝ)) :=
    DenseRange.piMap (X := fun _ : E => ℚ) (Y := fun _ => ℝ)
      (f := fun _ => (Rat.cast : ℚ → ℝ)) (fun _ => Rat.denseRange_cast)
  have ha : DenseRange (fun u : Triple V → ℚ => fun t => (u t:ℝ)) :=
    DenseRange.piMap (X := fun _ : Triple V => ℚ) (Y := fun _ => ℝ)
      (f := fun _ => (Rat.cast : ℚ → ℝ)) (fun _ => Rat.denseRange_cast)
  exact hd.prodMap ha

variable [DecidableEq V] (σ : E → ℝ)

private def fill (x : Coords V E ℝ) : Variables V E :=
  ⟨fun e => if σ e = 1 then x.1 e else 0,
   fun t => if Distinct t then x.2 t else 0⟩

private def fillQ (x : Coords V E ℚ) : RationalVariables V E :=
  ⟨fun e => if σ e = 1 then x.1 e else 0,
   fun t => if Distinct t then x.2 t else 0⟩

private theorem fillQ_real (x : Coords V E ℚ) : (fillQ σ x).real = fill σ (liftQ x) := by
  unfold RationalVariables.real fill fillQ liftQ
  congr 1 <;> funext i <;> split <;> simp_all

private theorem fill_affine (x : Coords V E ℝ) : Affine σ (fill σ x) := by
  constructor <;> intro i h <;> simp [fill,h]

private theorem fill_eq {X : Variables V E} (h : Affine σ X) : fill σ (X.d,X.α) = X := by
  obtain ⟨d,α⟩ := X
  unfold fill
  congr 1
  · funext e
    split
    · rfl
    · exact (h.1 e ‹_›).symm
  · funext t
    split
    · rfl
    · exact (h.2 t ‹_›).symm

private theorem fill_d_cont :
    Continuous (fun x : Coords V E ℝ => (fill σ x).d) := by
  apply continuous_pi
  intro e
  by_cases he : σ e = 1 <;> simp only [fill,he,ite_true,ite_false] <;> fun_prop

private theorem fill_alpha_cont :
    Continuous (fun x : Coords V E ℝ => (fill σ x).α) := by
  apply continuous_pi
  intro t
  by_cases ht : Distinct t <;> simp only [fill,ht,ite_true,ite_false] <;> fun_prop

variable [Fintype V] [Fintype E] (P : Program V E G B)

private def region : Set (Coords V E ℝ) := {x | Primal P σ (fill σ x)}

theorem slack_mix (d u : E → ℝ) (α β : Alphas V) {a b : ℝ} (hab : a+b=1) :
    primalSlack P (selected σ) (a • d + b • u) (a • α + b • β) =
      a • primalSlack P (selected σ) d α + b • primalSlack P (selected σ) u β := by
  let w := selected σ
  have hx : (∑ e, (w e - (a • d + b • u) e) • pair (P.left e) (P.right e)) =
      a • (∑ e, (w e - d e) • pair (P.left e) (P.right e)) +
      b • (∑ e, (w e - u e) • pair (P.left e) (P.right e)) := by
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    rw [smul_smul, smul_smul, ← add_smul]
    congr 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -(w e) * hab
  have hy : (∑ t, (a • α + b • β) t • triangle t) =
      a • (∑ t, α t • triangle t) + b • (∑ t, β t • triangle t) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib,
      Finset.smul_sum, smul_smul]
  unfold primalSlack
  unfold w at hx
  rw [hx, hy, show b = 1-a by linarith]
  module

private theorem region_convex : Convex ℝ (region σ P) := by
  intro x hx y hy a b ha hb hab
  change Primal P σ (fill σ x) at hx
  change Primal P σ (fill σ y) at hy
  have hd : (fill σ (a • x + b • y)).d = a • (fill σ x).d + b • (fill σ y).d := by
    funext e
    by_cases he : σ e = 1 <;> simp [fill,he]
  have hα : (fill σ (a • x + b • y)).α = a • (fill σ x).α + b • (fill σ y).α := by
    funext t
    by_cases ht : Distinct t <;> simp [fill,ht]
  refine ⟨fill_affine σ _,?_,?_,?_,?_⟩
  · rw [hd]
    exact add_nonneg (smul_nonneg ha hx.lo) (smul_nonneg hb hy.lo)
  · rw [hd]
    exact (convex_Iic (𝕜 := ℝ) (selected σ)) hx.hi hy.hi ha hb hab
  · rw [hα]
    exact add_nonneg (smul_nonneg ha hx.alpha) (smul_nonneg hb hy.alpha)
  · rw [slack,hd,hα,slack_mix σ P _ _ _ _ hab]
    exact cone_convex hx.psd hy.psd ha hb hab

private theorem distance_cont (g : V) (Z : Variables V E) :
    Continuous (fun x : Coords V E ℝ => distanceSq P σ g (fill σ x) Z) := by
  have hd := fill_d_cont (V := V) σ
  have ha := fill_alpha_cont (V := V) σ
  have hq : Continuous (fun x : Coords V E ℝ => slack P σ (fill σ x)) := by
    unfold slack primalSlack
    fun_prop
  simp only [distanceSq, ground, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

private theorem interior_of_inner (g : V) (Z : Variables V E) (r : ℝ) (hr : 0 < r)
    (hz : Affine σ Z)
    (hi : ∀ X, Affine σ X → distanceSq P σ g X Z ≤ r^2 → Primal P σ X) :
    (interior (region σ P)).Nonempty := by
  let U := {x : Coords V E ℝ | distanceSq P σ g (fill σ x) Z < r^2}
  have ho : IsOpen U := isOpen_lt (distance_cont σ P g Z) continuous_const
  have hs : U ⊆ region σ P := fun x hx => hi _ (fill_affine σ x) hx.le
  refine ⟨(Z.d,Z.α), interior_maximal hs ho ?_⟩
  change distanceSq P σ g (fill σ (Z.d,Z.α)) Z < r^2
  rw [fill_eq σ hz]
  simpa [distanceSq] using (sq_pos_of_pos hr)

/-- An open strict sublevel set meeting the feasible region also meets
its interior. This is the step that mixes with the interior center. -/
private theorem rational_approx (hint : (interior (region σ P)).Nonempty)
    (δ : ℚ) (hδ : 0 < δ) :
    ∃ Z : RationalVariables V E, Primal P σ Z.real ∧
      ∀ X, Primal P σ X → bill P.p Z.real.d ≤ bill P.p X.d + δ := by
  let cost (x : Coords V E ℝ) := bill P.p (fill σ x).d
  let costs := cost '' region σ P
  have hne : costs.Nonempty := (hint.mono interior_subset).image cost
  have hl : BddBelow costs := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    change Primal P σ (fill σ x) at hx
    exact Finset.sum_nonneg fun e _ => mul_nonneg (P.prize_nn e) (hx.lo e)
  let U := {x | cost x < sInf costs + (δ:ℝ)}
  have hc : Continuous cost := by
    have hd := fill_d_cont (V := V) σ
    unfold cost bill
    fun_prop
  have ho : IsOpen U := isOpen_lt hc continuous_const
  have hδ' : 0 < (δ:ℝ) := by exact_mod_cast hδ
  obtain ⟨_, ⟨x,hx,rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hδ')
  have hx' : x ∈ closure (interior (region σ P)) := by
    rw [(region_convex σ P).closure_interior_eq_closure_of_nonempty_interior hint]
    exact subset_closure hx
  obtain ⟨y,hy⟩ := mem_closure_iff.mp hx' U ho hlt
  obtain ⟨_, ⟨hq,hq'⟩,q,rfl⟩ := mem_closure_iff.mp (dense_liftQ y)
    (U ∩ interior (region σ P)) (ho.inter isOpen_interior) hy
  refine ⟨fillQ σ q, ?_⟩
  rw [fillQ_real]
  refine ⟨interior_subset hq', ?_⟩
  intro X hX
  have hm : bill P.p X.d ∈ costs := by
    refine ⟨(X.d,X.α), ?_, ?_⟩
    · change Primal P σ (fill σ (X.d,X.α))
      rwa [fill_eq σ hX.affine]
    · unfold cost
      rw [fill_eq σ hX.affine]
  exact le_trans (le_of_lt hq) (add_le_add_left (csInf_le hl hm) _)

/-- A single choice of rational approximate solutions satisfies the dKV
postcondition for every grounding. The choice depends only on the program,
the selection and the requested error. This theorem concerns existence. -/
theorem exists_dkv (P : Program V E G B) (σ : E → ℝ) :
    ∃ solve : ℚ → RationalVariables V E, ∀ g : V, DKV P σ g solve := by
  classical
  have h (δ : ℚ) : ∃ Z : RationalVariables V E,
      (interior (region σ P)).Nonempty → 0 < δ →
      Primal P σ Z.real ∧
      ∀ X, Primal P σ X → bill P.p Z.real.d ≤ bill P.p X.d + δ := by
    by_cases ha : (interior (region σ P)).Nonempty ∧ 0 < δ
    · obtain ⟨Z,hZ⟩ := rational_approx σ P ha.1 δ ha.2
      exact ⟨Z,fun _ _ => hZ⟩
    · exact ⟨⟨0,0⟩, fun hi hδ => (ha ⟨hi,hδ⟩).elim⟩
  choose solve hs using h
  refine ⟨solve, ?_⟩
  intro g c ε p _ _ _ Z r R hr _ hz hi _ δ hδ
  exact hs δ (interior_of_inner σ P g Z.real r (by exact_mod_cast hr) hz hi) hδ

end ThinTrees.Midpoint.SDP
