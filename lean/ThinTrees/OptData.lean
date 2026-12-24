module

public import ThinTrees.MidpointData

@[expose] public section

/-! # Coordinates and the affine slice for weak optimization (Lemma 3.6) -/

noncomputable section
namespace ThinTrees.Midpoint

variable {V E G B : Type*}

/-- Perturbations in all displayed coordinates, after substituting the fixed
entries. The sup bound follows in particular from the same Euclidean bound
on the independent coordinates, since fixed signs have magnitude one. -/
structure Close (X Y : Point V E G B) (ρ : ℝ) : Prop where
  N (i j : V) : |Y.N i j - X.N i j| ≤ ρ
  s (e : E) : |Y.s e - X.s e| ≤ ρ
  u (a : G) : |Y.u a - X.u a| ≤ ρ
  c (a : G) : |Y.c a - X.c a| ≤ ρ
  D (a : G) (i j : V) : |Y.D a i j - X.D a i j| ≤ ρ
  r (a : G) (e : E) : |Y.r a e - X.r a e| ≤ ρ
  K (b : B) (i j : V) : |Y.K b i j - X.K b i j| ≤ ρ
  z (b : B) (e : E) : |Y.z b e - X.z b e| ≤ ρ

namespace Program

variable (P : Program V E G B) [DecidableEq E]

structure Slice (σ : E → ℝ) (U : Finset E) (X : Point V E G B) : Prop where
  N_symm (i j : V) : X.N i j = X.N j i
  N_diag (i : V) : X.N i i = 0
  D_symm (a : G) (i j : V) : X.D a i j = X.D a j i
  D_diag (a : G) (i : V) : X.D a i i = 0
  r_fixed (a : G) (e : E) : e ∉ U → X.r a e = σ e * X.u a
  K_symm (b : B) : (X.K b).IsHermitian
  K_diag (b : B) (i : V) : X.K b i i = 1
  z_fixed (b : B) (e : E) : e ∉ U → X.z b e = σ e * (1 - P.read (X.K b) e)

variable {P} {σ : E → ℝ} {U : Finset E} {X : Point V E G B}

theorem Feasible.slice (h : P.Feasible σ U X) : P.Slice σ U X :=
  ⟨h.semi.symm, h.semi.diag, fun a => (h.sub a).symm, fun a => (h.sub a).diag,
    h.r_fixed, fun b => (h.psd b).1, h.diag, h.z_fixed⟩

/-- Input promises needed for the optimization step. -/
structure Data (P : Program (E × Bool) E G B) (σ : E → ℝ) : Prop where
  eps_le : P.ε ≤ 1 / 16
  prizes (e : E) : 0 < P.p e ∧ P.p e ≤ 1
  max_q (a : G) : P.q a ≤ 4
  bin_pos (b : B) : 0 < P.t b
  left (e : E) : P.left e = (e, false)
  right (e : E) : P.right e = (e, true)
  sign (e : E) : σ e = 1 ∨ σ e = -1

variable (P' : Program (E × Bool) E G B)

def lam (b : B) : ℝ := min 1 (P'.t b) / 8

def center (σ : E → ℝ) (U : Finset E) : Point (E × Bool) E G B where
  N := Matrix.of fun i j => if i = j then 0 else 1
  s e := P'.p e / 8
  u _ := 1 / 32
  c _ := 1 / 32
  D a := Matrix.of fun i j => if i = j then 0 else
    if i.1 = P'.edge a ∧ j.1 = P'.edge a then 3 / 8 else 1 / 2
  r _ e := if e ∈ U then 0 else σ e * (1 / 32)
  K b := P'.lam b • (1 : Matrix _ _ ℝ) +
    (1 - P'.lam b) • Matrix.vecMulVec (fun _ => (1 : ℝ)) (star (fun _ => 1))
  z b e := if e ∈ U then 0 else σ e * P'.lam b

variable {P'} (h : P'.Data σ)

include h in
omit [DecidableEq E] in
theorem Data.four_le : 4 ≤ P'.A := by
  have hε := P'.eps_pos
  rw [A, le_div_iff₀ (by positivity)]
  nlinarith [h.eps_le]

include h in
omit [DecidableEq E] in
theorem Data.lam_pos (b : B) : 0 < P'.lam b := by
  have := h.bin_pos b
  unfold lam
  positivity

omit [DecidableEq E] in
theorem lam_le (b : B) : P'.lam b ≤ 1 / 8 ∧ P'.lam b ≤ P'.t b / 8 :=
  ⟨div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num),
    div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)⟩

theorem center_K (b : B) {i j : E × Bool} (hij : i ≠ j) :
    (P'.center σ U).K b i j = 1 - P'.lam b := by
  simp [center, hij, Matrix.vecMulVec]

include h in
theorem Data.center_slice (U : Finset E) : P'.Slice σ U (P'.center σ U) where
  N_symm i j := by simp [center, eq_comm]
  N_diag i := by simp [center]
  D_symm a i j := by simp [center, eq_comm, and_comm]
  D_diag a i := by simp [center]
  r_fixed a e he := by simp [center, he]
  K_symm b := by
    have hl := show 0 ≤ 1 - P'.lam b by linarith [(lam_le (P' := P') b).1]
    exact ((Matrix.PosDef.one.smul (h.lam_pos b)).add_posSemidef
      ((Matrix.posSemidef_vecMulVec_self_star (fun _ => (1:ℝ))).smul hl)).1
  K_diag b i := by simp [center, Matrix.vecMulVec]
  z_fixed b e he := by
    rw [read, h.left, h.right, center_K b (by simp)]
    simp [center, he]

variable [Fintype E] [Fintype B]
omit [DecidableEq E]

/-- The scalar gradient estimates below use common lower bounds on the slacks.
The factors 64 and 1000 cover the half-slack restriction for the scalar tests.
The kernel restrictions are imposed separately at each scale. -/
def radii (P : Program (E × Bool) E G B) : Finset ℝ := by
  classical
  exact insert (1 / (1000 * (1 + Fintype.card (E × Bool) + 2 * Fintype.card E : ℝ)^2))
    ((Finset.univ.image fun e => P.p e / 64) ∪
     (Finset.univ.image fun b => P.lam b / (4 * Fintype.card (E × Bool) + 4)))

theorem radii_ne : P'.radii.Nonempty := by
  classical
  unfold radii
  exact Finset.insert_nonempty _ _

def radius (P : Program (E × Bool) E G B) : ℝ := P.radii.min' radii_ne

include h in
theorem Data.radius_pos : 0 < P'.radius := by
  classical
  apply (Finset.lt_min'_iff _ _).mpr
  intro v hv
  simp only [radii, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hv
  rcases hv with rfl | ⟨e, _, rfl⟩ | ⟨b, _, rfl⟩
  · positivity
  · exact div_pos (h.prizes _).1 (by norm_num)
  · exact div_pos (h.lam_pos _) (by positivity)

theorem radius_small : P'.radius ≤ 1 / 1000 ∧ Fintype.card E * P'.radius ≤ 1 / 1000 := by
  classical
  let d := (1 + Fintype.card (E × Bool) + 2 * Fintype.card E : ℝ)
  have hd : 0 < d := by unfold d; positivity
  have hd₁ : 1 ≤ d := by
    unfold d
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card E),
      Nat.cast_nonneg (α := ℝ) (Fintype.card (E × Bool))]
  have hd₂ : (Fintype.card E : ℝ) ≤ d := by
    unfold d
    linarith [
      Nat.cast_nonneg (α := ℝ) (Fintype.card E), Nat.cast_nonneg (α := ℝ) (Fintype.card (E × Bool))]
  have hu : P'.radius ≤ 1 / (1000 * d^2) := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  refine ⟨hu.trans ?_, (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)).trans ?_⟩
  · field_simp
    nlinarith
  · field_simp
    nlinarith

theorem radius_prize (e : E) : P'.radius ≤ P'.p e / 64 := by
  classical
  apply Finset.min'_le
  simp only [radii, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
  exact Or.inr (Or.inl ⟨e, Finset.mem_univ _, rfl⟩)

theorem radius_bin (b : B) :
    P'.radius ≤ P'.lam b / (4 * Fintype.card (E × Bool) + 4) := by
  classical
  apply Finset.min'_le
  simp only [radii, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
  exact Or.inr (Or.inr ⟨b, Finset.mem_univ _, rfl⟩)

end Program
end ThinTrees.Midpoint
