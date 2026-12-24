module

public import Mathlib

@[expose] public section
/-!
# Prices for upper bounds on a compact convex set

A strictly feasible point lets us normalize a separating functional by its
objective coefficient. No sign condition on the original objective is needed.
-/

noncomputable section

open scoped BigOperators
open Set

namespace ThinTrees

variable {m : ℕ}

private def priceUnit (i : Fin m) : Fin m → ℝ :=
  fun j => if i = j then 1 else 0

/-- Coordinates of the separating functional, with the objective coordinate last. -/
private theorem price_expand (f : ((Fin m → ℝ) × ℝ) →L[ℝ] ℝ)
    (y : Fin m → ℝ) (t : ℝ) :
    f (y, t) = (∑ i, f (priceUnit i, 0) * y i) + f (0, 1) * t := by
  let g := f.toLinearMap.comp (LinearMap.inl ℝ (Fin m → ℝ) ℝ)
  have hy : y = ∑ i, y i • priceUnit i := by
    funext j
    simp [Finset.sum_apply, priceUnit, mul_ite]
  have hg : g y = ∑ i, f (priceUnit i, 0) * y i := by
    calc
      g y = g (∑ i, y i • priceUnit i) := congrArg g hy
      _ = ∑ i, f (priceUnit i, 0) * y i := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul, smul_eq_mul, mul_comm]; rfl
  have hp : (y, t) = (y, (0 : ℝ)) + t • ((0 : Fin m → ℝ), (1 : ℝ)) := by
    apply Prod.ext
    · change y = y + t • (0 : Fin m → ℝ)
      simp
    · change t = (0 : ℝ) + t • (1 : ℝ)
      simp
  calc
    f (y, t) = f ((y, (0 : ℝ)) + t • ((0 : Fin m → ℝ), (1 : ℝ))) := congrArg f hp
    _ = g y + t * f (0, 1) := by rw [map_add, map_smul, smul_eq_mul]; rfl
    _ = _ := by rw [hg, mul_comm t]

/-- Extend the upper separation inequality to the boundary by approaching
each point from strictly below in every coordinate. -/
private theorem price_boundary (b : Fin m → ℝ) (d u : ℝ)
    (f : ((Fin m → ℝ) × ℝ) →L[ℝ] ℝ)
    (h : ∀ (a : Fin m → ℝ) (t : ℝ), (∀ i, a i < b i) → t < d → f (a, t) < u)
    (y : Fin m → ℝ) (hy : ∀ i, y i ≤ b i) :
    f (y, d) ≤ u := by
  let γ : ℝ → (Fin m → ℝ) × ℝ := fun r => ((fun i => y i - r), d - r)
  have hc : Continuous γ := by
    unfold γ
    fun_prop
  have hsub : Ioi (0 : ℝ) ⊆ {r : ℝ | f (γ r) ≤ u} := by
    intro r hr
    change 0 < r at hr
    exact (h (fun i => y i - r) (d - r)
      (fun i => (sub_lt_self _ hr).trans_le (hy i)) (sub_lt_self _ hr)).le
  have hclosed : IsClosed {r : ℝ | f (γ r) ≤ u} :=
    isClosed_le (f.continuous.comp hc) continuous_const
  have hzero : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by
    rw [closure_Ioi]
    exact le_rfl
  have hlim : f (γ 0) ≤ u := closure_minimal hsub hclosed hzero
  simpa [γ] using hlim

/-- Minimize a signed linear objective subject to upper bounds. The output
point minimizes the objective plus the nonnegative prices over all of F.
The prices have the same value at the output point and at the cap vector. -/
theorem price_certificate (F : Set (Fin m → ℝ)) (hF : Convex ℝ F) (hK : IsCompact F)
    (x b : Fin m → ℝ) (hx : x ∈ F) (hstrict : ∀ e, x e < b e)
    (c : (Fin m → ℝ) →ₗ[ℝ] ℝ) :
    ∃ (z p : Fin m → ℝ), z ∈ F ∧ (∀ e, z e ≤ b e) ∧ (∀ e, 0 ≤ p e) ∧
      (∑ e, p e * z e) = (∑ e, p e * b e) ∧
      ∀ y ∈ F, c z + (∑ e, p e * z e) ≤ c y + (∑ e, p e * y e) := by
  let B := {y : Fin m → ℝ | ∀ i, y i ≤ b i}
  have hB : IsClosed B := by
    rw [show B = ⋂ i, {y : Fin m → ℝ | y i ≤ b i} by ext y; simp [B]]
    exact isClosed_iInter fun i => isClosed_le (continuous_apply i) continuous_const
  have hxB : x ∈ F ∩ B := ⟨hx, fun i => (hstrict i).le⟩
  obtain ⟨z, ⟨hzF, hzb⟩, hmin⟩ := (hK.inter_right hB).exists_isMinOn
    ⟨x, hxB⟩ c.continuous_of_finiteDimensional.continuousOn
  change ∀ i, z i ≤ b i at hzb
  let O := {y : Fin m → ℝ | ∀ i, y i < b i}
  have hOpen : IsOpen O := by
    rw [show O = ⋂ i, {y : Fin m → ℝ | y i < b i} by ext y; simp [O]]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i) continuous_const
  have hConv : Convex ℝ O := by
    intro y hy w hw s t hs ht hst i
    have hyi : y i ∈ Iio (b i) := hy i
    have hwi : w i ∈ Iio (b i) := hw i
    exact (convex_Iio (𝕜 := ℝ) (b i)) hyi hwi hs ht hst
  let L := (LinearMap.id : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)).prod c
  have hdis : Disjoint (O ×ˢ Iio (c z)) (L '' F) := by
    rw [Set.disjoint_left]
    rintro _ ho ⟨y, hy, rfl⟩
    have hyO : ∀ i, y i < b i := ho.1
    have hzy := isMinOn_iff.mp hmin y ⟨hy, fun i => (hyO i).le⟩
    exact (not_lt_of_ge hzy) ho.2
  obtain ⟨f, u, hlo, hhi⟩ := geometric_hahn_banach_open
    (hConv.prod (convex_Iio (c z))) (hOpen.prod isOpen_Iio) (hF.linear_image L) hdis
  have hgraph (y : Fin m → ℝ) (hy : y ∈ F) : u ≤ f (y, c y) :=
    hhi (L y) ⟨y, hy, rfl⟩
  have hweak := price_boundary b (c z) u f (fun a t ha ht => hlo (a, t) ⟨ha, ht⟩)
  let r : Fin m → ℝ := fun i => f (priceUnit i, 0)
  let q : ℝ := f (0, 1)
  have hcoord (y : Fin m → ℝ) (t : ℝ) :
      f (y, t) = (∑ i, r i * y i) + q * t := price_expand f y t
  -- Strict feasibility forces the coefficient of the objective to be positive.
  have hq : 0 < q := by
    have hs : f (x, c z - 1) < f (x, c x) :=
      (hlo (x, c z - 1) ⟨hstrict, sub_lt_self _ zero_lt_one⟩).trans_le (hgraph x hx)
    rw [hcoord, hcoord] at hs
    have hcx : c z ≤ c x := isMinOn_iff.mp hmin x hxB
    by_contra! hn
    have hd : c z - 1 ≤ c x := (sub_le_self _ zero_le_one).trans hcx
    have hrev := mul_le_mul_of_nonpos_left hd hn
    linarith only [hs, hrev]
  -- Decreasing a single coordinate from the optimizer cannot raise the separator.
  have hr (i : Fin m) : 0 ≤ r i := by
    have hb' (j : Fin m) : (z - priceUnit i) j ≤ b j := by
      have hn : 0 ≤ priceUnit i j := by unfold priceUnit; split <;> norm_num
      exact (sub_le_self _ hn).trans (hzb j)
    have h : f ((z, c z) - (priceUnit i, (0 : ℝ))) ≤ f (z, c z) := by
      have he : (z, c z) - (priceUnit i, (0 : ℝ)) = (z - priceUnit i, c z) := by
        apply Prod.ext
        · rfl
        · change c z - 0 = c z
          simp
      rw [he]
      exact (hweak _ hb').trans (hgraph z hzF)
    rw [map_sub] at h
    change 0 ≤ f (priceUnit i, 0)
    linarith only [h]
  have heq : (∑ i, r i * z i) = (∑ i, r i * b i) := by
    apply le_antisymm
    · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hzb i) (hr i)
    · have hh := (hweak b (fun i => le_rfl)).trans (hgraph z hzF)
      rw [hcoord, hcoord] at hh
      linarith only [hh]
  let p : Fin m → ℝ := fun i => r i / q
  have hscale (y : Fin m → ℝ) :
      (∑ i, p i * y i) = (∑ i, r i * y i) / q := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => div_mul_eq_mul_div (r i) q (y i)
  refine ⟨z, p, hzF, hzb, fun i => div_nonneg (hr i) hq.le, ?_, ?_⟩
  · rw [hscale, hscale, heq]
  · intro y hy
    have hval (a : Fin m → ℝ) : q * (c a + (∑ i, p i * a i)) = f (a, c a) := by
      rw [hcoord, hscale, mul_add, mul_comm q (_ / q), div_mul_cancel₀ _ hq.ne', add_comm]
    apply (mul_le_mul_iff_right₀ hq).mp
    rw [hval, hval]
    exact (hweak z hzb).trans (hgraph y hy)

end ThinTrees
