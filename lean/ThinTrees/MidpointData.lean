module

public import ThinTrees.Entropy
public import ThinTrees.ClustersDet

@[expose] public section

/-!
# The convex program of Section 3

A generic set of positions and generic grid and bin indices suffice for
Lemma 3.2. Bounds at the root use the *particular* grids and bins in the
paper. At this stage only positivity of the scales and the first grid
point bound are used.
-/

noncomputable section
namespace ThinTrees.Midpoint

variable {V E G B : Type*}

/-- A semimetric need not separate distinct positions. -/
structure Semi (N : Matrix V V ℝ) : Prop where
  nn (i j : V) : 0 ≤ N i j
  symm (i j : V) : N i j = N j i
  diag (i : V) : N i i = 0
  tri (i j k : V) : N i k ≤ N i j + N j k

/-- The list is encoded by its ordered pairs and its consecutive links. -/
structure Program (V E G B : Type*) where
  left : E → V
  right : E → V
  path : Finset (V × V)
  ε : ℝ
  C : ℝ
  p : E → ℝ
  edge : G → E
  q : G → ℝ
  t : B → ℝ
  eps_pos : 0 < ε
  coeff_nn : 0 ≤ C
  prize_nn (e : E) : 0 ≤ p e
  grid_pos (a : G) : 0 < q a
  grid_min (a : G) : p (edge a) ≤ 4 / ε ^ 2 * q a
  bin_nn (b : B) : 0 ≤ t b

/-- All variables of a single feasible point. -/
structure Point (V E G B : Type*) where
  N : Matrix V V ℝ
  s : E → ℝ
  u : G → ℝ
  c : G → ℝ
  D : G → Matrix V V ℝ
  r : G → E → ℝ
  K : B → Matrix V V ℝ
  z : B → E → ℝ

namespace Program
variable (P : Program V E G B)

def A : ℝ := 4 / P.ε ^ 2
theorem A_pos : 0 < P.A := by
  have := P.eps_pos
  unfold A
  positivity

def read (N : Matrix V V ℝ) (e : E) : ℝ := N (P.left e) (P.right e)
def endpoints (F : Finset E) : F × Bool → V :=
  fun (e, b) => if b then P.left e else P.right e

def psi (X : Point V E G B) (a : G) : ℝ :=
  P.q a * X.c a + P.read (X.D a) (P.edge a)

variable [DecidableEq E]

/-- The free set is `U`. Values of `σ` on `U` are ignored. -/
structure Feasible (σ : E → ℝ) (U : Finset E) (X : Point V E G B) : Prop where
  semi : Semi X.N
  diameter (i j : V) : X.N i j ≤ 2
  score_box (e : E) : 0 ≤ X.s e ∧ X.s e ≤ min (P.p e) (P.read X.N e)
  sub (a : G) : Semi (X.D a)
  residual (a : G) : Semi (X.N - X.D a)
  u_box (a : G) : 0 ≤ X.u a ∧ X.u a ≤ P.A
  c_box (a : G) : 0 ≤ X.c a ∧ X.c a ≤ P.A
  qc (a : G) : P.q a * X.c a ≤ P.read X.N (P.edge a) / 2
  psi_le (a : G) : P.psi X a ≤ P.read X.N (P.edge a)
  r_fixed (a : G) (e : E) : e ∉ U → X.r a e = σ e * X.u a
  own (a : G) : 2 * X.s (P.edge a) - P.read X.N (P.edge a) ≤ P.q a * X.r a (P.edge a)
  bessel (a : G) : X.u a ^ 2 + (∑ e ∈ U, X.r a e ^ 2) / 2 ≤ 2 * P.A * X.c a
  tangent (a b : G) : P.edge a ≠ P.edge b → ∀ e,
    P.q b / (2 * P.A) * (X.r a e - X.r b e) ^ 2 ≤
      P.q b * X.c a + P.read (X.D a) (P.edge b) - P.psi X b
  psd (b : B) : (X.K b).PosSemidef
  diag (b : B) (i : V) : X.K b i i = 1
  kernel (b : B) (i j : V) : i ≠ j → 1 - X.K b i j ≤ P.t b * X.N i j
  z_fixed (b : B) (e : E) : e ∉ U → X.z b e = σ e * (1 - P.read (X.K b) e)
  score (b : B) (e : E) : P.t b * P.p e ≤ P.ε →
    P.t b * ((2 - P.ε / 2) * X.s e - P.read X.N e) ≤ X.z b e
  entropy (b : B) (F : Finset E) : ∑ e ∈ F ∩ U, X.z b e ^ 2 ≤
    16 * Real.log (1 + (X.K b).submatrix (P.endpoints F) (P.endpoints F)).det

variable [Fintype E]

def objective (N : Matrix V V ℝ) (s : E → ℝ) : ℝ :=
  ∑ e, s e - (1 / 2 + P.ε) * (∑ e, P.read N e) -
    P.C * ∑ ij ∈ P.path, N ij.1 ij.2

def scores (σ : E → ℝ) (U : Finset E) : Set ℝ :=
  {v | ∃ X, P.Feasible σ U X ∧ P.objective X.N X.s = v}

def value (σ : E → ℝ) (U : Finset E) : ℝ := sSup (P.scores σ U)

/-- An upper bound suffices to take suprema, so the argument works without
requiring separate compactness or attainment results. -/
theorem scores_bdd (σ : E → ℝ) (U : Finset E) : BddAbove (P.scores σ U) := by
  refine ⟨∑ e, P.p e, ?_⟩
  rintro _ ⟨X, h, rfl⟩
  have h1 : ∑ e, X.s e ≤ ∑ e, P.p e := Finset.sum_le_sum fun e _ =>
    (h.score_box e).2.trans (min_le_left _ _)
  have he := P.eps_pos
  exact (sub_le_self _ (mul_nonneg P.coeff_nn
    (Finset.sum_nonneg fun _ _ => h.semi.nn _ _))).trans
    ((sub_le_self _ (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
      h.semi.nn _ _))).trans h1)

theorem objective_le_value {σ : E → ℝ} {U : Finset E} {X : Point V E G B}
    (h : P.Feasible σ U X) : P.objective X.N X.s ≤ P.value σ U :=
  le_csSup (P.scores_bdd σ U) ⟨X, h, rfl⟩

end Program

theorem logdet_one_add_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} (hk : K.PosSemidef) : 0 ≤ Real.log (1 + K).det := by
  rw [ThinTrees.Clusters.logdet_spectral hk]
  exact Finset.sum_nonneg fun i _ => Real.log_nonneg (le_add_of_nonneg_right (hk.eigenvalues_nonneg i))

end ThinTrees.Midpoint
