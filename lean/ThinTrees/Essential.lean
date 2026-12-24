module

public import Mathlib

@[expose] public section

/-!
# Section 3, indispensable edges (`lem:essential`)

The vertices are positions and the symbols are distinct edge labels. A link records
its discount Ψ, so a chord parallel to a path edge survives as a separate edge.
The path-edge relation may be any relation (use adjacency of consecutive positions).
We prove the bound for walks, allowing repeated edges and zero lengths.
-/

noncomputable section

namespace ThinTrees.Chords

variable {V E : Type*}

/-- Variables of the relaxation at the empty assignment. For a selected chord,
use the grid index corresponding to the first grid point at or above its distance.
The other grid indices are irrelevant to this estimate. -/
structure Data (V E : Type*) where
  left : E → V
  right : E → V
  ε : ℝ
  N : V → V → ℝ
  s : E → ℝ
  q : E → ℝ
  u : E → ℝ
  c : E → ℝ
  D : E → V → V → ℝ
  r : E → E → ℝ
  J : Finset E

namespace Data

variable (x : Data V E)

def A : ℝ := 4 / x.ε ^ 2
def κ : ℝ := x.ε ^ 2 / x.A
def n (e : E) : ℝ := x.N (x.left e) (x.right e)
def d (e g : E) : ℝ := x.D e (x.left g) (x.right g)
def ψ (e : E) : ℝ := x.q e * x.c e + x.d e e
def w (e : E) : ℝ := x.n e - x.ψ e / 2
/-- Retain only the indicated chord labels. -/
def restrict (J : Finset E) : Data V E := { x with J := J }

/-- Only the constraints used by this lemma. The hypotheses on `J` express
positive gain and choice of grid point.
The diagonal equalities of the semimetrics are included for empty walks. -/
structure Relaxed [Fintype E] : Prop where
  ε_pos : 0 < x.ε
  ε_le : x.ε ≤ 1 / 16
  N_nonneg (a b : V) : 0 ≤ x.N a b
  N_symm (a b : V) : x.N a b = x.N b a
  N_diag (a : V) : x.N a a = 0
  N_triangle (a b c : V) : x.N a c ≤ x.N a b + x.N b c
  D_nonneg (e : E) : e ∈ x.J → ∀ a b, 0 ≤ x.D e a b
  D_symm (e : E) : e ∈ x.J → ∀ a b, x.D e a b = x.D e b a
  D_diag (e : E) : e ∈ x.J → ∀ a, x.D e a a = 0
  residual_triangle (e : E) : e ∈ x.J → ∀ a b c,
    x.N a c - x.D e a c ≤ (x.N a b - x.D e a b) + (x.N b c - x.D e b c)
  score_le (e : E) : e ∈ x.J → x.s e ≤ x.n e
  useful (e : E) : e ∈ x.J → (1 / 2 + x.ε) * x.n e < x.s e
  grid (e : E) : e ∈ x.J → x.n e ≤ x.q e ∧ x.q e ≤ (1 + x.κ / 1000) * x.n e
  qc (e : E) : e ∈ x.J → x.q e * x.c e ≤ x.n e / 2
  ψ_le (e : E) : e ∈ x.J → x.ψ e ≤ x.n e
  own (e : E) : e ∈ x.J → 2 * x.s e - x.n e ≤ x.q e * x.r e e
  bessel (e : E) : e ∈ x.J →
    x.u e ^ 2 + (∑ f, x.r e f ^ 2) / 2 ≤ 2 * x.A * x.c e
  tangent (e g : E) : e ∈ x.J → g ∈ x.J → e ≠ g → ∀ f,
    x.q g / (2 * x.A) * (x.r e f - x.r g f) ^ 2 ≤
      x.q g * x.c e + x.d e g - x.ψ g

/-- An independent colour class of the directed graph of large correlations. -/
structure Feasible [Fintype E] : Prop extends x.Relaxed where
  noArc (e g : E) : e ∈ x.J → g ∈ x.J → e ≠ g → x.r e g < x.ε / 2

variable {x} [Fintype E]

namespace Relaxed

theorem A_pos (h : x.Relaxed) : 0 < x.A := by
  have := h.ε_pos
  unfold A
  positivity

theorem κ_pos (h : x.Relaxed) : 0 < x.κ := by
  exact div_pos (pow_pos h.ε_pos 2) h.A_pos

theorem κ_le (h : x.Relaxed) : x.κ ≤ 1 := by
  have hsq : x.ε ^ 2 ≤ 1 := by nlinarith [h.ε_pos, h.ε_le]
  apply (div_le_iff₀ h.A_pos).2
  rw [one_mul]
  refine hsq.trans ?_
  unfold A
  exact (le_div_iff₀ (pow_pos h.ε_pos 2)).2 (by linarith)

theorem n_pos (h : x.Relaxed) {e : E} (he : e ∈ x.J) : 0 < x.n e := by
  have hn : 0 ≤ x.n e := h.N_nonneg _ _
  have hgain := h.useful e he
  have hs := h.score_le e he
  exact lt_of_le_of_ne hn fun heq => by rw [← heq] at hgain hs; linarith

/-- Equation `eq:rootbias` from usefulness, the grid spacing and the Bessel inequality. -/
theorem root_bias (h : x.Relaxed) {e : E} (he : e ∈ x.J) :
    x.ε ≤ x.r e e ∧ (∑ f, x.r e f ^ 2) ≤ 4 * x.A * x.c e ∧
    x.κ / 4 ≤ x.c e ∧ x.c e ≤ 1 / 2 := by
  have hn := h.n_pos he
  obtain ⟨hq, hq'⟩ := h.grid e he
  have hqpos := hn.trans_le hq
  have hq2 : x.q e ≤ 2 * x.n e :=
    hq'.trans (mul_le_mul_of_nonneg_right (by linarith [h.κ_le]) hn.le)
  have hr : x.ε ≤ x.r e e := by
    apply (mul_le_mul_iff_right₀ hqpos).mp
    linarith only [mul_le_mul_of_nonneg_right hq2 h.ε_pos.le, h.useful e he, h.own e he]
  have hrSum : (∑ f, x.r e f ^ 2) ≤ 4 * x.A * x.c e := by
    linarith only [h.bessel e he, sq_nonneg (x.u e)]
  refine ⟨hr, hrSum, ?_, ?_⟩
  · have hdiag : x.r e e ^ 2 ≤ ∑ f, x.r e f ^ 2 :=
      Finset.single_le_sum (f := fun f => x.r e f ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ e)
    unfold κ
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
    apply (div_le_iff₀ h.A_pos).mpr
    linarith only [hdiag, hrSum, pow_le_pow_left₀ h.ε_pos.le hr 2]
  · apply (mul_le_mul_iff_right₀ hqpos).mp
    linarith only [hq, h.qc e he]

theorem weight_bounds (h : x.Relaxed) {e : E} (he : e ∈ x.J) :
    x.n e / 2 ≤ x.w e ∧ x.w e ≤ x.n e := by
  have hc : 0 ≤ x.c e := by linarith [(h.root_bias he).2.2.1, h.κ_pos]
  have hψ : 0 ≤ x.ψ e :=
    add_nonneg (mul_nonneg ((h.n_pos he).le.trans (h.grid e he).1) hc)
      (h.D_nonneg e he _ _)
  unfold w
  constructor <;> linarith [h.ψ_le e he]

end Relaxed

namespace Feasible

/-- The tangent inequality at `f = g` gives a quantitative loss for every other chord. -/
theorem other_chord (h : x.Feasible) {e g : E}
    (he : e ∈ x.J) (hg : g ∈ x.J) (hne : e ≠ g) :
    x.κ * x.n g / 10 ≤ x.n g * x.c e + x.d e g - x.ψ g := by
  have hn := h.n_pos hg
  obtain ⟨hq, hq'⟩ := h.grid g hg
  have hqpos := hn.trans_le hq
  have hsquare : (x.ε / 2)^2 ≤ (x.r e g - x.r g g)^2 := by
    rw [show (x.r e g - x.r g g)^2 = (x.r g g - x.r e g)^2 by ring]
    exact pow_le_pow_left₀ (by linarith [h.ε_pos])
      (by linarith only [h.noArc e g he hg hne, (h.root_bias hg).1]) 2
  have hgap : x.q g * x.κ / 8 ≤ x.q g * x.c e + x.d e g - x.ψ g := by
    calc
      _ = x.q g / (2 * x.A) * (x.ε / 2)^2 := by unfold κ; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hsquare
        (div_nonneg hqpos.le (by linarith [h.A_pos]))).trans (h.tangent e g he hg hne g)
  have hround := mul_le_mul_of_nonneg_left (h.root_bias he).2.2.2 (sub_nonneg.mpr hq)
  linarith only [hround, hgap, hq', mul_le_mul_of_nonneg_left hq h.κ_pos.le,
    mul_nonneg h.κ_pos.le hn.le]

end Feasible

variable (x)

/-- A step in the augmented path graph. The `keep` predicate lets us remove a
single label without removing other links on the same pair of positions.
Here `adj` is the symmetric relation of consecutive positions. -/
inductive Link (adj : V → V → Prop) (keep : E → Prop) : V → V → ℝ → Prop where
  | path {a b : V} (ha : adj a b) : Link adj keep a b 0
  | chord (g : E) (hg : g ∈ x.J) (hk : keep g) :
      Link adj keep (x.left g) (x.right g) (x.ψ g)
  | reverse (g : E) (hg : g ∈ x.J) (hk : keep g) :
      Link adj keep (x.right g) (x.left g) (x.ψ g)

/-- A walk, indexed by endpoints and total length. -/
inductive Walk (adj : V → V → Prop) (keep : E → Prop) : V → V → ℝ → Prop where
  | nil (a : V) : Walk adj keep a a 0
  | cons {a b z : V} {discount len : ℝ} (step : x.Link adj keep a b discount)
      (tail : Walk adj keep b z len) :
      Walk adj keep a z (x.N a b - discount / 2 + len)

variable {x} {adj : V → V → Prop} {keep : E → Prop}

namespace Feasible

/-- The semimetric on positions is bounded by twice the length of every walk in H. -/
theorem le_twice_length (h : x.Feasible) {a b : V} {len : ℝ}
    (P : x.Walk adj keep a b len) : x.N a b ≤ 2 * len := by
  induction P with
  | nil a => rw [h.N_diag]; norm_num
  | @cons a b z discount len step _ ih =>
    have hd : discount ≤ x.N a b := by
      cases step with
      | path => exact h.N_nonneg _ _
      | chord g hg _ => exact h.ψ_le g hg
      | reverse g hg _ => rw [h.N_symm]; exact h.ψ_le g hg
    linarith only [h.N_triangle a b z, hd, ih]

/-- A path edge uses the lower bound on c, while a chord uses the tangent inequality. -/
theorem link_bound (h : x.Feasible) {e : E} (he : e ∈ x.J)
    {a b : V} {discount : ℝ} (step : x.Link adj (fun g => e ≠ g) a b discount) :
    x.κ * x.N a b / 10 ≤ x.N a b * x.c e + x.D e a b - discount := by
  cases step with
  | path =>
    have hb := mul_le_mul_of_nonneg_left (h.root_bias he).2.2.1 (h.N_nonneg a b)
    linarith only [hb, h.D_nonneg e he a b, mul_nonneg h.κ_pos.le (h.N_nonneg a b)]
  | chord g hg hne => exact h.other_chord he hg hne
  | reverse g hg hne =>
    rw [h.N_symm, h.D_symm e he]
    exact h.other_chord he hg hne

/-- The sums S of N, T of D, and R of chord discounts along a walk.
The triangle inequalities for N and N-D give the two endpoint bounds. -/
theorem walk_sums (h : x.Feasible) {e : E} (he : e ∈ x.J)
    {a b : V} {len : ℝ} (P : x.Walk adj (fun g => e ≠ g) a b len) :
    ∃ S T R : ℝ, len = S - R / 2 ∧ x.N a b ≤ S ∧
      x.N a b - x.D e a b ≤ S - T ∧ R ≤ S * x.c e + T - x.κ * S / 10 := by
  induction P with
  | nil a =>
    exact ⟨0, 0, 0, by simp [h.N_diag, h.D_diag e he]⟩
  | @cons a b z discount len step _ ih =>
    obtain ⟨S, T, R, hl, hn, hd, hr⟩ := ih
    refine ⟨x.N a b + S, x.D e a b + T, discount + R, ?_, ?_, ?_, ?_⟩
    · linarith only [hl]
    · exact (h.N_triangle a b z).trans (by gcongr)
    · linarith only [h.residual_triangle e he a b z, hd]
    · linarith only [hr, h.link_bound he step]

/-- Lemma `lem:essential`. Every walk in H minus the chord e between the endpoints
of e has length at least (1 + κ/20) times the weight of e. -/
theorem essential (h : x.Feasible) {e : E} (he : e ∈ x.J) {len : ℝ}
    (P : x.Walk adj (fun g => e ≠ g) (x.left e) (x.right e) len) :
    (1 + x.κ / 20) * x.w e ≤ len := by
  obtain ⟨S, T, R, hl, hn, hd, hr⟩ := h.walk_sums he P
  change x.n e ≤ S at hn
  change x.n e - x.d e e ≤ S - T at hd
  obtain ⟨_, _, hcl, hcu⟩ := h.root_bias he
  have hc : 0 ≤ x.c e := by linarith only [hcl, h.κ_pos]
  have hdiscount : R - x.ψ e ≤ 3 / 2 * (S - x.n e) - x.κ * S / 10 := by
    unfold ψ
    linarith only [hr, hd, mul_le_mul_of_nonneg_right (h.grid e he).1 hc,
      mul_le_mul_of_nonneg_left hcu (sub_nonneg.mpr hn)]
  have hexcess : (S - x.n e) / 4 + x.κ * S / 20 ≤ len - x.w e := by
    unfold w
    linarith only [hl, hdiscount]
  have hw := (h.weight_bounds he).2.trans hn
  linarith only [hn, hexcess, mul_le_mul_of_nonneg_left hw h.κ_pos.le]

end Feasible
end Data
end ThinTrees.Chords
