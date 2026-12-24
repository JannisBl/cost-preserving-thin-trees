module

public import ThinTrees.MidpointData

@[expose] public section

/-! # Coordinatewise averaging in the partial assignment program -/

noncomputable section
namespace ThinTrees.Midpoint

variable {V E G B : Type*}

private def avg (N M : Matrix V V ℝ) := (1 / 2 : ℝ) • (N + M)
private theorem avg_apply (N M : Matrix V V ℝ) (i j : V) :
    avg N M i j = (N i j + M i j) / 2 := by
  simp only [avg, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply]
  ring

private theorem Semi.avg_semi {N M : Matrix V V ℝ} (hn : Semi N) (hm : Semi M) :
    Semi (avg N M) where
  nn i j := by rw [avg_apply]; exact div_nonneg (add_nonneg (hn.nn _ _) (hm.nn _ _)) (by norm_num)
  symm i j := by rw [avg_apply, avg_apply, hn.symm i j, hm.symm i j]
  diag i := by simp [avg_apply, hn.diag, hm.diag]
  tri i j k := by
    simp only [avg_apply]
    linarith only [hn.tri i j k, hm.tri i j k]

/-- The reversal and agreement properties required for averaging. -/
structure Branch [DecidableEq E] (σ σ₁ σ₂ : E → ℝ) (U T : Finset E) : Prop where
  disjoint : Disjoint U T
  size : T.card ≤ 2
  agree (e : E) : e ∉ U ∪ T → σ₁ e = σ e ∧ σ₂ e = σ e
  reverse (e : E) : e ∈ T → (σ₁ e = 1 ∧ σ₂ e = -1) ∨ (σ₁ e = -1 ∧ σ₂ e = 1)

def average (X Y : Point V E G B) : Point V E G B where
  N := (1 / 2 : ℝ) • (X.N + Y.N)
  s e := (X.s e + Y.s e) / 2
  u a := (X.u a + Y.u a) / 2
  c a := (X.c a + Y.c a) / 2
  D a := (1 / 2 : ℝ) • (X.D a + Y.D a)
  r a e := (X.r a e + Y.r a e) / 2
  K b := (1 / 2 : ℝ) • (X.K b + Y.K b)
  z b e := (X.z b e + Y.z b e) / 2

namespace Program

variable (P : Program V E G B) [DecidableEq E] {σ σ₁ σ₂ : E → ℝ}
  {U T : Finset E} {X Y : Point V E G B}

omit [DecidableEq E] in
private theorem avg_read (N M : Matrix V V ℝ) (e : E) :
    P.read ((1 / 2 : ℝ) • (N + M)) e = (P.read N e + P.read M e) / 2 :=
  avg_apply _ _ _ _

omit [DecidableEq E] in
private theorem avg_psi (X Y : Point V E G B) (a : G) :
    P.psi (average X Y) a = (P.psi X a + P.psi Y a) / 2 := by
  simp only [psi, average, avg_read]
  ring

private theorem avg_entropy (br : Branch σ σ₁ σ₂ U T)
    (hx : P.Feasible σ₁ U X) (hy : P.Feasible σ₂ U Y) (b : B) (F : Finset E) :
    ∑ e ∈ F ∩ (U ∪ T), (average X Y).z b e ^ 2 ≤
    16 * Real.log (1 + ((average X Y).K b).submatrix (P.endpoints F) (P.endpoints F)).det := by
  let i := P.endpoints F
  let a : ↥(F ∩ T : Finset E) → F × Bool :=
    fun e => (⟨e.1, (Finset.mem_inter.mp e.2).1⟩, true)
  let c : ↥(F ∩ T : Finset E) → F × Bool :=
    fun e => (⟨e.1, (Finset.mem_inter.mp e.2).1⟩, false)
  have hd : Disjoint (F ∩ U) (F ∩ T) :=
    br.disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
  have hv := (Finset.card_le_card (Finset.inter_subset_right (s₁ := F) (s₂ := T))).trans br.size
  rw [Finset.inter_union_distrib_left]
  apply entropy_midpoint ((hx.psd b).submatrix i) ((hy.psd b).submatrix i)
    (fun j => hx.diag b (i j)) (fun j => hy.diag b (i j)) _ _ hd hv (X.z b) (Y.z b)
      a c _ (hx.entropy b F) (hy.entropy b F)
  intro e
  have he := (Finset.mem_inter.mp e.2).2
  have he' := Finset.disjoint_right.mp br.disjoint he
  rw [hx.z_fixed b e he', hy.z_fixed b e he']
  change OppositeSigns _ _ (1 - P.read (X.K b) e) (1 - P.read (Y.K b) e)
  rcases br.reverse e he with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> simp [OppositeSigns, ha, hb]

/-- All constraints are preserved at the parent. -/
theorem feasible_average (br : Branch σ σ₁ σ₂ U T)
    (hx : P.Feasible σ₁ U X) (hy : P.Feasible σ₂ U Y) :
    P.Feasible σ (U ∪ T) (average X Y) where
  semi := hx.semi.avg_semi hy.semi
  diameter i j := by
    change avg X.N Y.N i j ≤ _
    rw [avg_apply]
    linarith only [hx.diameter i j, hy.diameter i j]
  score_box e := by
    obtain ⟨h₁,h₂⟩ := hx.score_box e
    obtain ⟨h₃,h₄⟩ := hy.score_box e
    simp only [le_min_iff] at h₂ h₄
    simp only [average, avg_read, le_min_iff]
    exact ⟨by linarith, by linarith, by linarith⟩
  sub a := (hx.sub a).avg_semi (hy.sub a)
  residual a := by
    convert (hx.residual a).avg_semi (hy.residual a) using 1
    simp only [average, avg]
    module
  u_box a := by
    simp only [average]
    constructor <;> linarith only [hx.u_box a, hy.u_box a]
  c_box a := by
    simp only [average]
    constructor <;> linarith only [hx.c_box a, hy.c_box a]
  qc a := by
    simp only [average, avg_read]
    linarith only [hx.qc a, hy.qc a]
  psi_le a := by
    rw [avg_psi]
    simp only [average, avg_read]
    linarith only [hx.psi_le a, hy.psi_le a]
  r_fixed a e he := by
    have hn := fun h => he (Finset.mem_union_left T h)
    simp only [average, hx.r_fixed a e hn, hy.r_fixed a e hn, (br.agree e he).1, (br.agree e he).2]
    ring
  own a := by
    simp only [average, avg_read]
    linarith only [hx.own a, hy.own a]
  bessel a := by
    apply bessel_midpoint U T br.disjoint br.size (X.r a) (Y.r a) _ _ _ _ _
      _ (hx.bessel a) (hy.bessel a)
    intro e he
    have hn := Finset.disjoint_right.mp br.disjoint he
    rw [hx.r_fixed a e hn, hy.r_fixed a e hn]
    rcases br.reverse e he with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> simp [OppositeSigns, ha, hb]
  tangent a b hab e := by
    rw [avg_psi]
    simp only [average, avg_read]
    have h := mul_nonneg (div_nonneg (P.grid_pos b).le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) P.A_pos.le))
      (sq_nonneg (X.r a e - X.r b e - (Y.r a e - Y.r b e)))
    linarith only [h, hx.tangent a b hab e, hy.tangent a b hab e]
  psd b := ((hx.psd b).add (hy.psd b)).smul (by norm_num)
  diag b i := by norm_num [average, hx.diag, hy.diag]
  kernel b i j hij := by
    change 1 - avg (X.K b) (Y.K b) i j ≤ P.t b * avg X.N Y.N i j
    rw [avg_apply, avg_apply]
    linarith only [hx.kernel b i j hij, hy.kernel b i j hij]
  z_fixed b e he := by
    have hn := fun h => he (Finset.mem_union_left T h)
    simp only [average, avg_read, hx.z_fixed b e hn, hy.z_fixed b e hn,
      (br.agree e he).1, (br.agree e he).2]
    ring
  score b e he := by
    simp only [average, avg_read]
    linarith only [hx.score b e he, hy.score b e he]
  entropy := P.avg_entropy br hx hy

variable [Fintype E]

theorem scores_nonempty (σ : E → ℝ) (U : Finset E) : (P.scores σ U).Nonempty := by
  let K : Matrix V V ℝ := Matrix.of fun _ _ => 1
  have hK : K.PosSemidef := by
    convert Matrix.posSemidef_vecMulVec_self_star (fun _ : V => (1 : ℝ)) using 1
    ext i j
    simp [K, Matrix.vecMulVec]
  let X : Point V E G B := ⟨0, 0, 0, 0, 0, 0, fun _ => K, 0⟩
  have hz : Semi (0 : Matrix V V ℝ) := by constructor <;> simp
  refine ⟨_, X, ?_, rfl⟩
  constructor
  all_goals simp [X, psi, read, K, P.A_pos.le, P.prize_nn, hz]
  · exact fun _ => hK
  · intro b F
    exact logdet_one_add_nonneg (hK.submatrix _)

omit [DecidableEq E] in
theorem average_objective (X Y : Point V E G B) :
    P.objective (average X Y).N (average X Y).s =
      (P.objective X.N X.s + P.objective Y.N Y.s) / 2 := by
  simp only [average, objective, avg_read, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
    ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Lemma 3.2, second assertion. Taking the two suprema in succession
also covers the case in which one has not yet proved attainment. -/
theorem value_midpoint (br : Branch σ σ₁ σ₂ U T) :
    (P.value σ₁ U + P.value σ₂ U) / 2 ≤ P.value σ (U ∪ T) := by
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  apply le_sub_iff_add_le.mp
  refine csSup_le (P.scores_nonempty σ₁ U) ?_
  rintro _ ⟨X,hx,rfl⟩
  apply le_sub_comm.mp
  refine csSup_le (P.scores_nonempty σ₂ U) ?_
  rintro _ ⟨Y,hy,rfl⟩
  have h := P.objective_le_value (P.feasible_average br hx hy)
  rw [average_objective] at h
  linarith only [h]

end Program
end ThinTrees.Midpoint
