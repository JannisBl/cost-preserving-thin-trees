module

public import ThinTrees.MidpointCone
public import ThinTrees.MidpointComplete

@[expose] public section

/-! # Separation for the deletion SDP

The variables in the box are deletion amounts (zero on negative symbols).
We separate the set of achievable cost and slack pairs from the cone of PSD
slacks below a lower bound for the cost. Positivity on every path link rules
out a horizontal separating hyperplane, the strict feasibility step in Slater's
argument. The dual distances then come from the normalized PSD functional.
-/

noncomputable section
namespace ThinTrees.Midpoint.SDP

open Set
variable {V E G B : Type*} [Fintype V]

private theorem slope_nn {s t : ℝ} (h : ∀ a : ℝ, 0 ≤ a → t ≤ a * s) : 0 ≤ s := by
  by_contra! hn
  have ht : t ≤ 0 := by simpa using h 0 le_rfl
  have hh := h ((t-1)/s) (div_nonneg_of_nonpos (by linarith) hn.le)
  rw [div_mul_cancel₀ _ hn.ne] at hh
  linarith

private theorem separate (T : Set (ℝ × Form V)) (ht : Convex ℝ T) (hne : T.Nonempty)
    (b : ℝ) (hcost : ∀ z ∈ T, z.2 ∈ cone V → b ≤ z.1) :
    ∃ (r : ℝ) (L : Form V →ₗ[ℝ] ℝ), 0 ≤ r ∧ (r = 0 → L ≠ 0) ∧
      (∀ q ∈ cone V, 0 ≤ L q) ∧ ∀ z ∈ T, r * b ≤ r * z.1 - L z.2 := by
  have hd : Disjoint (interior (Iic b ×ˢ cone V)) T := by
    rw [interior_prod_eq, interior_Iic, Set.disjoint_left]
    exact fun z hz h => not_lt.mpr (hcost z h (interior_subset hz.2)) hz.1
  have hi : (interior (Iic b ×ˢ cone V)).Nonempty := by
    rw [interior_prod_eq, interior_Iic]
    exact nonempty_Iio.prod cone_interior
  obtain ⟨f,u,hf,hs,ht'⟩ := geometric_hahn_banach_of_nonempty_interior
    ((convex_Iic b).prod cone_convex) ht hd hi hne
  let r := f (1, 0)
  let L := -(f.toLinearMap.comp (LinearMap.inr ℝ ℝ (Form V)))
  have he (x : ℝ) (q : Form V) : f (x,q) = r*x - L q := by
    change f (x,q) = f (1,0)*x - -f (0,q)
    rw [sub_neg_eq_add, mul_comm, ← smul_eq_mul, ← map_smul, ← map_add]
    simp
  have hs' (x : ℝ) (q : Form V) (hx : x ≤ b) (hq : q ∈ cone V) :
      r*x - L q ≤ u := (he x q).symm.le.trans (hs (x,q) ⟨hx,hq⟩)
  have hz : (0 : Form V) ∈ cone V := fun x => by simp
  refine ⟨r,L,?_,?_,?_,?_⟩
  · apply slope_nn (t := r*b-u)
    intro a ha
    have h := hs' (b-a) 0 (sub_le_self _ ha) hz
    rw [map_zero] at h
    linarith
  · intro hr hl
    apply hf
    apply ContinuousLinearMap.ext
    rintro ⟨x,q⟩
    simp [he, hr, hl]
  · intro q hq
    apply slope_nn (t := r*b-u)
    intro a ha
    have hc : a • q ∈ cone V := fun x => by
      rw [map_smul, smul_eq_mul]
      exact mul_nonneg ha (hq x)
    have h := hs' b _ le_rfl hc
    rw [map_smul, smul_eq_mul] at h
    linarith
  · rintro ⟨x,q⟩ h
    have hu := hs' b 0 le_rfl hz
    rw [map_zero, sub_zero] at hu
    exact hu.trans ((ht' (x,q) h).trans_eq (he x q))

variable [DecidableEq V] [Fintype E]

abbrev Alphas (V : Type*) := V × V × V → ℝ

def bill (p d : E → ℝ) : ℝ := ∑ e, p e * d e

def primalSlack (P : Program V E G B) (w d : E → ℝ) (α : Alphas V) : Form V :=
  (1/2 + P.ε) • (∑ e, pair (P.left e) (P.right e)) +
  P.C • (∑ ij ∈ P.path, pair ij.1 ij.2) -
  (∑ e, (w e - d e) • pair (P.left e) (P.right e)) -
  (∑ t, α t • triangle t)

def graph (P : Program V E G B) (w : E → ℝ) : Set (ℝ × Form V) :=
  {z | ∃ (d : E → ℝ) (α : Alphas V), 0 ≤ d ∧ d ≤ w ∧ 0 ≤ α ∧
    (bill P.p d, primalSlack P w d α) = z}

theorem graph_convex (P : Program V E G B) (w : E → ℝ) : Convex ℝ (graph P w) := by
  rintro _ ⟨d,α,hd,hdw,hα,rfl⟩ _ ⟨u,β,hu,huw,hβ,rfl⟩ a b ha hb hab
  refine ⟨a • d + b • u, a • α + b • β, add_nonneg (smul_nonneg ha hd)
    (smul_nonneg hb hu), ?_, add_nonneg (smul_nonneg ha hα) (smul_nonneg hb hβ), ?_⟩
  · exact ((convex_Iic (𝕜 := ℝ) w) hdw huw ha hb hab)
  apply Prod.ext
  · change bill P.p (a • d + b • u) = a * bill P.p d + b * bill P.p u
    simp only [bill, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  change primalSlack P w _ _ = a • primalSlack P w d α + b • primalSlack P w u β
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
  rw [hx, hy]
  rw [show b = 1-a by linarith]
  module

/-- Coefficients of the triangle multipliers are nonnegative. -/
private theorem triangles_nn {P : Program V E G B} {w : E → ℝ} (hw : 0 ≤ w)
    {r b : ℝ} {L : Form V →ₗ[ℝ] ℝ}
    (h : ∀ z ∈ graph P w, r*b ≤ r*z.1 - L z.2) (t : V × V × V) :
    0 ≤ L (triangle t) := by
  apply slope_nn (t := r*b - r*bill P.p w + L (primalSlack P w w 0))
  intro a ha
  let α : Alphas V := Pi.single t a
  have hα : 0 ≤ α := fun i => by simp [α, Pi.single_apply]; split <;> simp [ha]
  have hc : (∑ s, α s • triangle s) = a • triangle t := by
    rw [Finset.sum_eq_single t]
    · simp [α]
    · intro i _ hi
      simp [α, hi]
    · simp
  have he : primalSlack P w w α = primalSlack P w w 0 - a • triangle t := by
    simp [primalSlack, hc]
  have hh := h _ ⟨w, α, hw, le_rfl, hα, rfl⟩
  dsimp only at hh
  rw [he, map_sub, map_smul, smul_eq_mul] at hh
  linarith only [hh]


variable (P : Program V E G B)

def charge (M : Matrix V V ℝ) : ℝ :=
  (1/2 + P.ε) * (∑ e, P.read M e) + P.C * (∑ ij ∈ P.path, M ij.1 ij.2)

omit [Fintype V] [DecidableEq V] in
theorem charge_nonneg {M : Matrix V V ℝ} (hm : Semi M) :
    0 ≤ charge P M := by
  have he := P.eps_pos
  exact add_nonneg
    (mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => hm.nn _ _)))
    (mul_nonneg P.coeff_nn (Finset.sum_nonneg fun _ _ => hm.nn _ _))

theorem evaluate (L : Form V →ₗ[ℝ] ℝ) (w d : E → ℝ) :
    L (primalSlack P w d 0) =
      charge P (distance L) - ∑ e, (w e-d e) * P.read (distance L) e := by
  simp [charge, primalSlack, distance, Program.read, map_sum]

omit [Fintype V] [DecidableEq V] in
/-- For a normalized prize vector and C ≥ 1 any dual objective at least zero
has entries at most one. -/
theorem diameter {M : Matrix V V ℝ} (hm : Semi M)
    (hpath : ∀ i j, M i j ≤ ∑ ij ∈ P.path, M ij.1 ij.2)
    (hc : 1 ≤ P.C) (hcost : charge P M ≤ 1) : ∀ i j, M i j ≤ 1 := by
  have he := P.eps_pos
  have hpos : 0 ≤ (1/2+P.ε) * (∑ e, P.read M e) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hm.nn _ _)
  have hn : 0 ≤ ∑ ij ∈ P.path, M ij.1 ij.2 := Finset.sum_nonneg fun _ _ => hm.nn _ _
  intro i j
  exact (hpath i j).trans
    ((le_mul_of_one_le_left hn hc).trans ((le_add_of_nonneg_left hpos).trans hcost))

/-- Strict feasibility excludes a separator with zero cost coefficient.
At full deletion the value on the slack is the sum of the two charges.
If both vanish then every distance vanishes along the path. -/
private theorem positive {w : E → ℝ} (hw : 0 ≤ w) (hc : 1 ≤ P.C)
    (hpath : ∀ M : Matrix V V ℝ, Semi M → ∀ i j, M i j ≤ ∑ ij ∈ P.path, M ij.1 ij.2)
    {r b : ℝ} {L : Form V →ₗ[ℝ] ℝ} (hr : 0 ≤ r) (hL : r = 0 → L ≠ 0)
    (hn : ∀ q ∈ cone V, 0 ≤ L q)
    (h : ∀ z ∈ graph P w, r*b ≤ r*z.1 - L z.2) : 0 < r := by
  by_contra! hz
  have hh := h _ ⟨w, 0, hw, le_rfl, le_rfl, rfl⟩
  have hr0 := le_antisymm hz hr
  simp only [evaluate, hr0, zero_mul, sub_self, Finset.sum_const_zero, sub_zero,
    zero_sub, neg_nonneg] at hh
  apply hL hr0
  apply eq_zero_of_dist
  have hm := semi_of_triangle L hn (triangles_nn hw h)
  have he := P.eps_pos
  have hpos : 0 ≤ (1/2+P.ε) * (∑ e, P.read (distance L) e) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hm.nn _ _)
  have hp : 0 ≤ ∑ ij ∈ P.path, distance L ij.1 ij.2 := Finset.sum_nonneg fun _ _ => hm.nn _ _
  exact fun i j => le_antisymm ((hpath _ hm i j).trans
    ((le_mul_of_one_le_left hp hc).trans ((le_add_of_nonneg_left hpos).trans hh))) (hm.nn i j)

omit [DecidableEq V] [Fintype V] in
/-- The one-dimensional Lagrangian minimization at a box. -/
private theorem box_min (w : E → ℝ) (hw : 0 ≤ w) (M : Matrix V V ℝ) :
    ∃ d : E → ℝ, 0 ≤ d ∧ d ≤ w ∧
      bill P.p d + (∑ e, (w e - d e) * P.read M e) = ∑ e, w e * min (P.p e) (P.read M e) := by
  let d := fun e => if P.p e ≤ P.read M e then w e else 0
  refine ⟨d, fun e => ?_, fun e => ?_, ?_⟩
  · dsimp [d]
    split; exacts [hw e, le_rfl]
  · dsimp [d]
    split; exacts [le_rfl, hw e]
  · unfold bill
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : P.p e ≤ P.read M e
    · simp [d, h, mul_comm]
    · simp [d, h, min_eq_right (le_of_not_ge h)]

/-- Finite-dimensional Slater lower certificate. If the primal objective is
bounded below by `b`, a squared Euclidean semimetric attains at least `b` in
the dual objective. The bound b may in particular be the primal infimum. -/
theorem slater [Nonempty V] (w : E → ℝ) (hw : 0 ≤ w) (hc : 1 ≤ P.C)
    (hpath : ∀ M : Matrix V V ℝ, Semi M → ∀ i j, M i j ≤ ∑ ij ∈ P.path, M ij.1 ij.2)
    (b : ℝ) (hcost : ∀ d α, 0 ≤ d → d ≤ w → 0 ≤ α → primalSlack P w d α ∈ cone V →
      b ≤ bill P.p d) :
    ∃ (M : Matrix V V ℝ) (v : V → EuclideanSpace ℝ V), Semi M ∧
      (∀ i j, M i j = ‖v i - v j‖ ^ 2) ∧
      b ≤ (∑ e, w e * min (P.p e) (P.read M e)) - charge P M := by
  have hne : (graph P w).Nonempty := ⟨_,w,0,hw,le_rfl,le_rfl,rfl⟩
  have hlo : ∀ z ∈ graph P w, z.2 ∈ cone V → b ≤ z.1 := by
    rintro _ ⟨d,α,hd,hdw,hα,rfl⟩ h
    exact hcost d α hd hdw hα h
  obtain ⟨r,Q,hr,hQ,hpos,h⟩ := separate _ (graph_convex P w) hne b hlo
  have hr' := positive P hw hc hpath hr hQ hpos h
  let L := r⁻¹ • Q
  have hn (q : Form V) (hq : q ∈ cone V) : 0 ≤ L q :=
    mul_nonneg (inv_nonneg.mpr hr) (hpos q hq)
  have ht (t : V × V × V) : 0 ≤ L (triangle t) :=
    mul_nonneg (inv_nonneg.mpr hr) (triangles_nn hw h t)
  have hm := semi_of_triangle L hn ht
  obtain ⟨v,hv⟩ := euclidean L hn (Classical.arbitrary V) hm
  refine ⟨distance L,v,hm,hv,?_⟩
  obtain ⟨d,hd,hdw,he⟩ := box_min P w hw (distance L)
  have h1 := h _ ⟨d,0,hd,hdw,le_rfl,rfl⟩
  have h2 : b ≤ bill P.p d - L (primalSlack P w d 0) := by
    apply (mul_le_mul_iff_right₀ hr').mp
    rw [mul_sub]
    change _ ≤ _ - r * (r⁻¹ * _)
    rw [mul_inv_cancel_left₀ hr'.ne']
    exact h1
  rw [evaluate] at h2
  linarith only [h2, he]

end ThinTrees.Midpoint.SDP
