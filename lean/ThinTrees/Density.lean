module

public import ThinTrees.Rational

@[expose] public section

/-! # Simultaneous rational approximation of incidence polytopes

Use one rational-linear map on all coefficients, coordinates and
right-hand sides. A map fixing 1 preserves each rational affine equality.
Pointwise convergence preserves any finite family of strict inequalities
eventually. The maps need not preserve the order on the entire real line.
-/

noncomputable section
namespace ThinTrees.Density
open Filter Topology Module

structure Projection where
  f : ℕ → ℝ →ₗ[ℚ] ℚ
  one (j : ℕ) : f j 1 = 1
  lim (a : ℝ) : Tendsto (fun j => (f j a : ℝ)) atTop (𝓝 a)

private theorem rational_sequence (a : ℝ) :
    ∃ q : ℕ → ℚ, Tendsto (fun j => (q j : ℝ)) atTop (𝓝 a) := by
  obtain ⟨x,hx,hl⟩ := mem_closure_iff_seq_limit.mp (Rat.denseRange_cast a)
  choose q hq using hx
  exact ⟨q,by simp only [hq]; exact hl⟩

/-- Approximate each basis element, extend linearly, and correct the
value at 1 by a linear functional that sends 1 to 1. -/
theorem exists_projection : Nonempty Projection := by
  let b := Basis.ofVectorSpace ℚ ℝ
  choose q hq using fun i => rational_sequence (b i)
  let g := fun j => b.constr ℚ (fun i => q i j)
  have hg (a : ℝ) : Tendsto (fun j => (g j a : ℝ)) atTop (𝓝 a) := by
    have ha : a ∈ Submodule.span ℚ (Set.range b) := by rw [b.span_eq]; trivial
    induction ha using Submodule.span_induction with
    | mem x h =>
      obtain ⟨i,rfl⟩ := h
      simpa only [g,Basis.constr_basis] using hq i
    | zero => simp
    | add x y _ _ hx hy =>
      simpa only [map_add,Rat.cast_add] using hx.add hy
    | smul c x _ hx =>
      simp only [map_smul]
      simpa only [Rat.smul_def,Rat.cast_mul,Rat.cast_id] using
        (tendsto_const_nhds (x := (c:ℝ))).mul hx
  obtain ⟨π,hπ⟩ := Projective.exists_dual_eq_one ℚ (one_ne_zero : (1:ℝ) ≠ 0)
  refine ⟨⟨fun j => g j + (1 - g j 1) • π,fun j => ?_,fun a => ?_⟩⟩
  · simp [hπ]
  have h := (hg a).add ((tendsto_const_nhds (x := (1:ℝ)) |>.sub (hg 1)).mul
    (tendsto_const_nhds (x := (π a:ℝ))))
  simpa [Rat.smul_def] using h

namespace Projection
variable {m : ℕ} (P : Projection)

def approx (x : EdgeVec m) (j : ℕ) : EdgeVec m := fun i => P.f j (x i)

theorem tendsto (x : EdgeVec m) : Tendsto (P.approx x) atTop (𝓝 x) :=
  tendsto_pi_nhds.mpr fun i => P.lim (x i)

theorem rational (x : EdgeVec m) (j : ℕ) : RationalPoint (P.approx x j) :=
  fun i => ⟨P.f j (x i),rfl⟩

theorem nonneg {a : ℝ} (ha : 0 ≤ a) : ∀ᶠ j in atTop, (0:ℝ) ≤ P.f j a := by
  rcases ha.eq_or_lt with rfl|h
  · simp
  exact ((P.lim a).eventually_const_lt h).mono fun _ h' => h'.le

theorem ordered {x y : EdgeVec m} (h : ∀ i, x i ≤ y i) :
    ∀ᶠ j in atTop, ∀ i, P.approx x j i ≤ P.approx y j i := by
  refine eventually_all.mpr fun i => ?_
  simpa only [approx,map_sub,Rat.cast_sub,sub_nonneg] using
    P.nonneg (sub_nonneg.mpr (h i))

theorem mem_hull {B : Set (Finset (Fin m))} {x : EdgeVec m}
    (hx : x ∈ convexHull ℝ (incidence '' B)) :
    ∀ᶠ j in atTop, P.approx x j ∈ convexHull ℝ (incidence '' B) := by
  classical
  let S := (B.toFinite.image incidence).toFinset
  have he : (↑S : Set (EdgeVec m)) = incidence '' B := Set.Finite.coe_toFinset _
  rw [← he] at hx ⊢
  obtain ⟨w,hw,h1,hmean⟩ := Finset.mem_convexHull'.mp hx
  have hpos : ∀ᶠ j in atTop, ∀ y ∈ S, (0:ℝ) ≤ P.f j (w y) :=
    (eventually_all_finset S).mpr fun y hy => P.nonneg (hw y hy)
  refine hpos.mono fun j hj => Finset.mem_convexHull'.mpr
    ⟨fun y => (P.f j (w y) : ℝ),hj,?_,?_⟩
  · rw [← Rat.cast_sum,← map_sum,h1,P.one,Rat.cast_one]
  funext i
  simp only [approx,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  have h := congrFun hmean i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
  rw [← h,map_sum,Rat.cast_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  obtain ⟨T,_,rfl⟩ := (show y ∈ incidence '' B from he ▸ (Finset.mem_coe.mpr hy))
  by_cases hi : i ∈ T <;> simp [incidence,hi]

end Projection

theorem constant_subseq {α : Type} [Finite α] (f : ℕ → α) :
    ∃ (a : α) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ j, f (φ j) = a := by
  obtain ⟨a,ha⟩ := Finite.exists_infinite_fiber f
  refine ⟨a,Nat.exists_strictMono_subsequence (P := fun i => f i = a) ?_⟩
  intro k
  obtain ⟨j,hj,hjk⟩ := (Set.infinite_coe_iff.mp ha).exists_gt k
  exact ⟨j,hjk,hj⟩

end ThinTrees.Density
