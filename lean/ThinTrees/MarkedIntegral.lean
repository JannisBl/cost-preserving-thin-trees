module

public import ThinTrees.MarkedIntersections

@[expose] public section

/-! # Integrating ball cuts over individual copy intervals -/

noncomputable section
open MeasureTheory
namespace ThinTrees.Marked.Instance

variable {I F V : Type} {M : Instance I F V}

/-- The edge-copy index can distinguish copies with identical endpoints. -/
structure Copies (M : Instance I F V) (K : Type) [Fintype K] where
  src : K → V
  dst : K → V
  cuts (s : V → Bool) : M.A s = ∑ k, cut s (src k) (dst k)
  length : M.D = ∑ k, M.d (src k) (dst k)

namespace Groups

/-- Distances from a point at parameter t on a separate interval of length d(u,v). -/
def edgePoint (M : Instance I F V) (u v : V) (t : ℝ) (a : V) :=
  min (M.d a u + t) (M.d a v + M.d u v - t)

theorem edgePoint_valid (h : M.Geometry) {u v : V} {t : ℝ} (ht : t ∈ Set.Icc 0 (M.d u v)) :
    Point M (edgePoint M u v t) := by
  constructor
  · intro a b
    have hu := h.tri a u b
    have hv := h.tri a v b
    rw [h.symm u b] at hu
    rw [h.symm v b] at hv
    have h₁ := h.tri b v u
    rw [h.symm v u] at h₁
    unfold edgePoint
    rcases ht with ⟨ht, ht'⟩
    have h₂ := h.tri b u v
    rcases le_total (M.d a u + t) (M.d a v + M.d u v - t) with ha | ha <;>
      rcases le_total (M.d b u + t) (M.d b v + M.d u v - t) with hb | hb <;>
      simp only [min_eq_left ha, min_eq_right ha, min_eq_left hb, min_eq_right hb] <;> linarith
  · intro a b
    unfold edgePoint
    rcases le_total (M.d b u + t) (M.d b v + M.d u v - t) with ht | ht
    · rw [min_eq_left ht]
      exact (min_le_left _ _).trans (by linarith [h.tri a b u])
    · rw [min_eq_right ht]
      exact (min_le_right _ _).trans (by linarith [h.tri a b v])

variable [Fintype I] [DecidableEq I] [DecidableEq F] {G : Groups M}
  {n : ℕ} {S T : Finset I}

namespace Batch

variable (B : Batch G n S)

/-- Each active set is measurable even if a ball has many ties. -/
theorem active_measurable (T : Finset I) (i : I) : MeasurableSet (B.active T i) :=
  measurableSet_Icc.diff ((B.assigned T i).measurableSet_biUnion fun _ _ => measurableSet_Icc)

theorem active_finite (T : Finset I) (i : I) : volume (B.active T i) ≠ ⊤ :=
  measure_ne_top_of_subset Set.sdiff_subset (by finiteness : volume (Set.Icc (B.u i) (B.radius i)) ≠ ⊤)

def crossing (T : Finset I) (i : I) (u v : V) : Set ℝ :=
  B.active T i ∩ Set.Ico (min (M.d (M.x i) u) (M.d (M.x i) v))
    (max (M.d (M.x i) u) (M.d (M.x i) v))

def slice (T : Finset I) (i : I) (u v : V) : Set ℝ :=
  Set.Icc 0 (M.d u v) ∩ (fun t => edgePoint M u v t (M.x i)) ⁻¹' B.active T i

theorem slice_measurable (T : Finset I) (i : I) (u v : V) :
    MeasurableSet (B.slice T i u v) := by
  have hm : Continuous (fun t => edgePoint M u v t (M.x i)) := by unfold edgePoint; fun_prop
  exact measurableSet_Icc.inter (hm.measurable (B.active_measurable T i))

theorem slice_finite (T : Finset I) (i : I) (u v : V) : volume (B.slice T i u v) ≠ ⊤ :=
  measure_ne_top_of_subset Set.inter_subset_left (by finiteness : volume (Set.Icc 0 (M.d u v)) ≠ ⊤)

/-- The cut radii lift isometrically into the copy interval, from whichever end
is nearer to the selected centre. This proves the required coarea inequality
directly by translation or reflection of Lebesgue measure. -/
theorem crossing_le_slice (h : M.Geometry) (T : Finset I) (i : I) (u v : V) :
    volume.real (B.crossing T i u v) ≤ volume.real (B.slice T i u v) := by
  let a := M.d (M.x i) u
  let b := M.d (M.x i) v
  have h₁ : b ≤ a + M.d u v := h.tri _ _ _
  have h₂ : a ≤ b + M.d u v := by unfold a b; rw [h.symm u v]; exact h.tri _ _ _
  suffices ∃ f : ℝ → ℝ, MeasurePreserving f volume volume ∧
      B.crossing T i u v ⊆ f ⁻¹' B.slice T i u v by
    obtain ⟨f, hf, hsub⟩ := this
    have hme := hf.measure_preimage (B.slice_measurable T i u v).nullMeasurableSet
    have hle := measureReal_mono (μ := volume) hsub (by rw [hme]; exact B.slice_finite T i u v)
    simpa only [Measure.real, hme] using hle
  rcases le_total a b with hab | hba
  · refine ⟨_, measurePreserving_sub_right volume a, ?_⟩
    rintro r ⟨hr, hr'⟩
    change r ∈ Set.Ico (min a b) (max a b) at hr'
    rw [min_eq_left hab, max_eq_right hab] at hr'
    obtain ⟨hl, hu⟩ := hr'
    refine ⟨⟨by dsimp; linarith, by dsimp; linarith⟩, ?_⟩
    change min (a + (r-a)) (b + M.d u v - (r-a)) ∈ B.active T i
    rw [min_eq_left (by linarith), add_sub_cancel]
    exact hr
  · refine ⟨_, volume.measurePreserving_sub_left (M.d u v + b), ?_⟩
    rintro r ⟨hr, hr'⟩
    change r ∈ Set.Ico (min a b) (max a b) at hr'
    rw [min_eq_right hba, max_eq_left hba] at hr'
    obtain ⟨hl, hu⟩ := hr'
    refine ⟨⟨by dsimp; linarith, by dsimp; linarith⟩, ?_⟩
    change min (a + (M.d u v+b-r)) (b + M.d u v - (M.d u v+b-r)) ∈ B.active T i
    rw [min_eq_right (by linarith), show b + M.d u v - (M.d u v+b-r) = r by ring]
    exact hr

theorem copy_bound (h : M.Geometry) (ht : B.Chosen T) (u v : V) :
    ∑ i ∈ T, volume.real (B.crossing T i u v) ≤ M.d u v := by
  have hd : (↑T : Set I).PairwiseDisjoint (fun i => B.slice T i u v) := by
    intro i hi j hj hne
    apply Set.disjoint_left.mpr
    intro t hti htj
    exact hne (B.active_unique h ht (edgePoint_valid h hti.1) hi hj hti.2 htj.2)
  refine (Finset.sum_le_sum (s := T) fun i _ => B.crossing_le_slice h T i u v).trans ?_
  rw [← measureReal_biUnion_finset hd (fun i _ => B.slice_measurable T i u v)
    (fun i _ => B.slice_finite T i u v)]
  have hsub : (⋃ i ∈ T, B.slice T i u v) ⊆ Set.Icc 0 (M.d u v) :=
    Set.iUnion₂_subset fun _ _ => Set.inter_subset_left
  exact (measureReal_mono hsub).trans (by rw [Real.volume_real_Icc, sub_zero,
    max_eq_left (h.nonneg u v)])


theorem active_length (h : M.Geometry) (ht : B.Chosen T) (i : I) :
    width n * M.r i / 2 ≤ volume.real (B.active T i) + 8 * ∑ q ∈ B.assigned T i, q.2 := by
  classical
  let H := Set.Icc (B.u i) (B.radius i)
  let E := ⋃ q ∈ B.assigned T i, excluded G T i q
  have he : MeasurableSet E :=
    (B.assigned T i).measurableSet_biUnion fun _ _ => measurableSet_Icc
  have hlen : width n * M.r i / 2 ≤ volume.real H := by
    unfold H radius
    rw [Real.volume_real_Icc, add_sub_cancel_left]
    exact le_max_left _ _
  have hconst : volume.real (H ∩ E) ≤ 8 * ∑ q ∈ B.assigned T i, q.2 := by
    unfold E
    simp only [Set.inter_iUnion, Finset.mul_sum]
    refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum ?_)
    intro q hq
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hq).1
    have hp := G.R_large (B.sub (ht.1 hj))
    have hR : 0 < (G.key j).2 := by change 0 < G.R j; linarith [h.r_pos j]
    refine (measureReal_mono (s₂ := excluded G T i (G.key j)) Set.inter_subset_right
      (by unfold excluded; finiteness)).trans ?_
    unfold excluded
    dsimp only
    rw [Real.volume_real_Icc]
    exact max_le (by linarith) (by positivity)
  have hh := measureReal_sdiff_add_inter (s := H) (μ := volume) he (by unfold H; finiteness)
  change width n * M.r i / 2 ≤ volume.real (H \ E) + _
  linarith only [hh, hconst, hlen]

theorem cut_radius (T : Finset I) {i : I} {r : ℝ} (hr : r ∈ B.active T i) (u v : V) (C : ℝ) :
    (B.crossing T i u v).indicator (fun _ => C) r = cut (M.ball (M.x i) r) u v * C := by
  simp only [Set.indicator, crossing, Set.mem_inter_iff, hr, true_and, Set.mem_Ico, min_le_iff,
    lt_max_iff, cut, ball]
  split_ifs <;> simp_all only [ne_eq, decide_eq_decide] <;> grind

variable [Fintype F] {K : Type} [Fintype K]

/-- Integrate the ball-cut certificate over active radii. -/
theorem integrate_one (h : M.Geometry) {C₀ : ℝ} (hb : M.BallTests C₀) (A : Copies M K)
    (T : Finset I) {i : I} (hi : i ∈ S) :
    Real.sqrt ((2:ℝ)^n) * volume.real (B.active T i) ≤
      (Real.sqrt 2 * C₀ / M.κ) * ∑ k, volume.real (B.crossing T i (A.src k) (A.dst k)) := by
  let c := Real.sqrt 2 * C₀ / M.κ
  let f := fun k => B.crossing T i (A.src k) (A.dst k)
  have hm (k : K) : MeasurableSet (f k) := (B.active_measurable T i).inter measurableSet_Ico
  have hfin (k : K) : volume (f k) ≠ ⊤ :=
    measure_ne_top_of_subset Set.inter_subset_left (B.active_finite T i)
  have hint (k : K) : Integrable ((f k).indicator (fun _ => c)) volume :=
    (integrable_indicator_iff (hm k)).mpr (integrableOn_const (hfin k))
  have hleft : Integrable ((B.active T i).indicator (fun _ => Real.sqrt ((2:ℝ)^n))) volume :=
    (integrable_indicator_iff (B.active_measurable T i)).mpr (integrableOn_const (B.active_finite T i))
  have hle : (B.active T i).indicator (fun _ => Real.sqrt ((2:ℝ)^n)) ≤
      fun r => ∑ k, (f k).indicator (fun _ => c) r := by
    intro r
    by_cases hr : r ∈ B.active T i
    · rw [Set.indicator_of_mem hr]
      have hu := hr.1.1
      have hn : (2:ℝ)^n ≤ (G.counted i r).card := by
        exact_mod_cast (B.win i hi).enough.trans (Finset.card_le_card (G.counted_mono i hu))
      refine (Real.sqrt_le_sqrt hn).trans ((G.ball_cut h hb ((B.win i hi).lo.trans hu)
        (hr.1.2.trans (B.radius_le h hi))).trans ?_)
      simp only [f, B.cut_radius T hr, ← Finset.sum_mul, ← A.cuts]
      unfold c
      exact le_of_eq (by ring)
    · rw [Set.indicator_of_notMem hr]
      have hmiss (k : K) : r ∉ f k := fun hk => hr hk.1
      simp only [fun k => Set.indicator_of_notMem (hmiss k) (fun _ => c), Finset.sum_const_zero]
      exact le_rfl
  have hres := integral_mono hleft (integrable_finsetSum _ (fun k _ => hint k)) hle
  rw [integral_finsetSum _ (fun k _ => hint k),
    integral_indicator_const _ (B.active_measurable T i)] at hres
  rw [smul_eq_mul] at hres
  rw [mul_comm, mul_comm (Real.sqrt 2 * C₀ / M.κ), Finset.sum_mul]
  refine hres.trans (Finset.sum_le_sum fun k _ => ?_)
  rw [integral_indicator_const c (hm k), smul_eq_mul]

theorem integrate (h : M.Geometry) {C₀ : ℝ} (hC : 0 ≤ C₀) (hb : M.BallTests C₀)
    (A : Copies M K) (ht : B.Chosen T) :
    Real.sqrt ((2:ℝ)^n) * (∑ i ∈ T, volume.real (B.active T i)) ≤
      (Real.sqrt 2 * C₀ / M.κ) * M.D := by
  have hh := Finset.sum_le_sum (s := T) fun i hi => B.integrate_one h hb A T (ht.1 hi)
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm (s := T) (t := Finset.univ)] at hh
  rw [A.length]
  exact hh.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ =>
    B.copy_bound h ht (A.src k) (A.dst k)) (div_nonneg (by positivity) h.κ_pos.le))

end Batch
end Groups
end ThinTrees.Marked.Instance
