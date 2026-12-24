module

public import ThinTrees.Root
public import ThinTrees.MidpointData

@[expose] public section

/-!
# Lemma 3.3 on the full convex program

Choose one grid row per useful symbol and retain the kernel for every relevant
bin. All costs and constraints in this file are those of the same program as
the midpoint lemma. The spanner reduction uses the interface `SpannerInput`.
-/

noncomputable section
namespace ThinTrees

/-- Uniform constants for the spanner input specified in `Chords.Data.SpannerAt`. -/
def SpannerInput : Prop :=
  ∃ (D : ℝ) (d : ℕ), 1 ≤ D ∧ ∀ (V E : Type) [Fintype V] (x : Chords.Data V E)
    (ord : Chords.Data.Order V), x.SpannerAt ord D d

namespace Midpoint.Program

variable {V E G B : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {P : Program V E G B} {X : Point V E G B} {σ : E → ℝ}

def geometric (p A ε : ℝ) (i : ℕ) : ℝ := p / A * (1 + ε^2/A/1000)^i

def inGrid (p A ε : ℝ) (i : ℕ) : Prop := i = 0 ∨ geometric p A ε (i-1) < 2*p

def inBins (p : E → ℝ) (A l : ℝ) : Prop :=
  0 < l ∧ (∃ k : ℤ, l = (2:ℝ)^k) ∧
    ∃ e : E, ∃ w : ℝ, l ≤ w ∧ w < 2*l ∧ p e / (2*A) ≤ w ∧ w ≤ 2

/-- The grid, bin, normalization and path conventions used for the root estimate. -/
structure RootSetup (P : Program V E G B) (ord : Chords.Data.Order V) : Prop where
  eps_le : P.ε ≤ 1/16
  prizes : ∀ e, 0 < P.p e
  normalized : ∑ e, P.p e = 1
  grid : ∀ e i, inGrid (P.p e) P.A P.ε i →
    ∃ a, P.edge a = e ∧ P.q a = geometric (P.p e) P.A P.ε i
  bins : ∀ l, inBins P.p P.A l → ∃ b, P.t b = P.ε / (4 * P.A * l)
  grid_max : ∀ a, P.q a ≤ 4
  bin_pos : ∀ b, 0 < P.t b
  path : P.path = Finset.univ.filter fun ij : V × V =>
    (ord ij.1).val + 1 = (ord ij.2).val

def useful (P : Program V E G B) (X : Point V E G B) : Finset E :=
  Finset.univ.filter fun e =>
    (1 / 2 + P.ε) * P.read X.N e < X.s e ∧ P.p e ≤ P.A * P.read X.N e

private theorem grid_round {p A ε n : ℝ} (hp : 0 < p) (ha : 0 < A) (he : 0 < ε)
    (hl : p ≤ A * n) (hu : n < 2*p) :
    ∃ i, inGrid p A ε i ∧ n ≤ geometric p A ε i ∧
      geometric p A ε i ≤ (1 + ε^2/A/1000) * n := by
  have hs : 0 < p / A := div_pos hp ha
  have hd : 1 < 1 + ε^2/A/1000 := by
    have : 0 < ε^2/A/1000 := by positivity
    linarith
  have hex : ∃ i : ℕ, n ≤ geometric p A ε i := by
    obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (n / (p/A)) hd
    exact ⟨i, by unfold geometric; rw [mul_comm]; exact ((div_lt_iff₀ hs).mp hi).le⟩
  let i := Nat.find hex
  have hlo : n ≤ geometric p A ε i := Nat.find_spec hex
  refine ⟨i, ?_, hlo, ?_⟩
  · by_cases hz : i = 0
    · exact Or.inl hz
    exact Or.inr ((lt_of_not_ge (Nat.find_min hex (show i - 1 < i by omega))).trans hu)
  · by_cases hz : i = 0
    · simp only [hz, geometric, pow_zero, mul_one]
      have hn : p / A ≤ n := (div_le_iff₀ ha).mpr (by linarith)
      exact hn.trans (le_mul_of_one_le_left (hs.le.trans hn) hd.le)
    have hprev : geometric p A ε (i - 1) < n :=
      lt_of_not_ge (Nat.find_min hex (show i - 1 < i by omega))
    have hstep : geometric p A ε i = (1 + ε^2/A/1000) * geometric p A ε (i-1) := by
      unfold geometric
      conv_lhs => rw [show i = i - 1 + 1 by omega, pow_succ]
      ring
    exact hstep.le.trans (mul_le_mul_of_nonneg_left hprev.le (by linarith))

variable {ord : Chords.Data.Order V}

private theorem RootSetup.exists_row (h : P.RootSetup ord) (hf : P.Feasible σ Finset.univ X)
    (e : E) : ∃ a, P.edge a = e ∧ (e ∈ P.useful X →
      P.read X.N e ≤ P.q a ∧ P.q a ≤ (1 + P.ε^2/P.A/1000) * P.read X.N e) := by
  by_cases hu : e ∈ P.useful X
  · obtain ⟨hg, hp⟩ := (Finset.mem_filter.mp hu).2
    have hn : 0 ≤ P.read X.N e := hf.semi.nn _ _
    have hlt : P.read X.N e < 2 * P.p e := by
      linarith only [hg, mul_nonneg P.eps_pos.le hn, (hf.score_box e).2.trans (min_le_left _ _)]
    obtain ⟨i, hi, hl, hr⟩ := grid_round (h.prizes e) P.A_pos P.eps_pos hp hlt
    obtain ⟨a, ha, hq⟩ := h.grid e i hi
    exact ⟨a, ha, fun _ => by rw [hq]; exact ⟨hl, hr⟩⟩
  obtain ⟨a, ha, _⟩ := h.grid e 0 (Or.inl rfl)
  exact ⟨a, ha, fun he => (hu he).elim⟩

def rows (P : Program V E G B) (X : Point V E G B) (a : E → G) : Chords.Data V E where
  left := P.left
  right := P.right
  ε := P.ε
  N := X.N
  s := X.s
  q e := P.q (a e)
  u e := X.u (a e)
  c e := X.c (a e)
  D e := X.D (a e)
  r e := X.r (a e)
  J := P.useful X

/-- Extract one row at the selected scale. In particular no independent
choice of relaxation variables is made for different clusters. -/
theorem RootSetup.project (h : P.RootSetup ord) (hf : P.Feasible σ Finset.univ X) :
    ∃ a : E → G, (P.rows X a).RootPoint P.p := by
  choose a hlabel hround using h.exists_row hf
  have hs (e : E) : X.s e ≤ P.read X.N e := (hf.score_box e).2.trans (min_le_right _ _)
  have hpsi (e : E) : P.psi X (a e) = (P.rows X a).ψ e := by
    unfold psi
    rw [hlabel]
    rfl
  refine ⟨a, ?_⟩
  refine {
    ε_pos := P.eps_pos
    ε_le := h.eps_le
    N_nonneg := hf.semi.nn
    N_symm := hf.semi.symm
    N_diag := hf.semi.diag
    N_triangle := hf.semi.tri
    D_nonneg := fun e _ => (hf.sub (a e)).nn
    D_symm := fun e _ => (hf.sub (a e)).symm
    D_diag := fun e _ => (hf.sub (a e)).diag
    residual_triangle := fun e _ => (hf.residual (a e)).tri
    score_le := fun e _ => hs e
    useful := fun e he => (Finset.mem_filter.mp (show e ∈ P.useful X from he)).2.1
    grid := hround
    qc := ?_
    ψ_le := ?_
    own := ?_
    bessel := fun e _ => hf.bessel (a e)
    tangent := ?_
    kernel := ?_
    normalized := h.normalized
    prize := P.prize_nn
    score := hs
    allUseful := ?_ }
  · intro e _
    have hh := hf.qc (a e)
    rw [hlabel] at hh
    exact hh
  · intro e _
    have hh := hf.psi_le (a e)
    rw [hlabel, hpsi] at hh
    exact hh
  · intro e _
    have hh := hf.own (a e)
    rw [hlabel] at hh
    exact hh
  · intro e g _ _ hne f
    have hh := hf.tangent (a e) (a g) (by rwa [hlabel, hlabel]) f
    rw [hlabel, hpsi] at hh
    exact hh
  · refine ⟨fun e he => (Finset.mem_filter.mp (show e ∈ P.useful X from he)).2.2,
      hf.diameter, ?_⟩
    intro l hl hk hw
    obtain ⟨b, hb⟩ := h.bins l ⟨hl, hk, hw⟩
    change P.t b = (P.rows X a).scale l at hb
    refine ⟨X.K b, X.z b, hf.psd b, hf.diag b, ?_, ?_, ?_⟩
    · rw [← hb]; exact hf.kernel b
    · rw [← hb]; exact hf.score b
    · intro F
      have hh := hf.entropy b F
      rw [Finset.inter_univ] at hh
      exact hh
  · intro e hg hp
    change 0 < X.s e - (1 / 2 + P.ε) * P.read X.N e at hg
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, sub_pos.mp hg, hp⟩

/-- Reduction of Lemma 3.3 to the spanner estimate. The integer threshold is
chosen before the number of positions, all program data, and ε. -/
theorem root_bound (hls : SpannerInput) :
    ∃ Λ₀ : ℕ, 1 ≤ Λ₀ ∧ ∀ Λ : ℕ, Λ₀ ≤ Λ →
      ∀ {V E G B : Type} [Fintype V] [Fintype E] [DecidableEq E]
        (P : Program V E G B) (ord : Chords.Data.Order V), P.RootSetup ord →
        P.C = Λ / P.ε^20 → ∀ σ, P.value σ Finset.univ ≤ P.ε^2 / 4 := by
  obtain ⟨D, d, hD, hsp⟩ := hls
  obtain ⟨K, hk, hlight⟩ := Chords.Data.uniform_lightness d hD
  refine ⟨⌈130 * K⌉₊ + 1, by omega, ?_⟩
  intro Λ hΛ V' E' G' B' _ _ _ P ord h hc σ
  refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨X, hf, rfl⟩
  obtain ⟨a, ha⟩ := h.project hf
  have hp := ha.payoff ord hD hk
    (hlight P.ε P.eps_pos (by linarith [h.eps_le])) (fun _ _ => hsp _ _ _ _)
    (show 130 * K ≤ Λ from (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega)))
  unfold objective
  rw [hc, div_eq_mul_inv (Λ : ℝ), h.path, Finset.sum_filter, ← Finset.univ_product_univ,
    Finset.sum_product]
  exact hp

end Midpoint.Program
end ThinTrees
