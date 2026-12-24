module

public import ThinTrees.ExecAdaptivePath
public import ThinTrees.ExecCompiled

@[expose] public section

/-! # Prize and cut guarantee independent of the move supplier -/

noncomputable section
namespace ThinTrees.ExecAdaptive
open ThinTrees.Runtime Runtime.ExecPrize Marginal PrizeAlgorithm MoveSearch Midpoint
open Runtime.PrizeRows (normalized)

variable {m b : ℕ} {O : Label m} {l : List (Ends m)} {p : QVector m} {ε : ℚ}
  {L : List (Trial m)} {R : Label m}

private theorem prize (hO : O.Nonempty)
    (hp : ∀ i, 0 ≤ (p i : ℝ)) (he : (0:ℝ) < ε)
    {Λ Λ₀ : ℕ} {V : Score m} {est : Estimate m}
    (hv : Estimates O l (fun i => (p i : ℝ)) ε Λ Λ₀ V (fun U R => (est U R : ℝ)))
    (path : Path (estimated p ε O est) O ∅ L R)
    (result : Subsets m → Subsets m → Prop)
    (hfinish : ∀ R ⊆ O, ∃ J ⊆ R, result R J ∧ HalfCuts l O J ε (Λ/(ε:ℝ)^20) ∧
      (ε:ℝ) * (cost (fun i => p i) (incidence R) - cost (fun i => p i) (incidence J)) ≤
      cost (fun i => p i) (incidence O) * (V ∅ R + (ε:ℝ)^2/4)) :
    R ⊆ O ∧ ∃ J ⊆ R, result R J ∧ (Λ₀ ≤ Λ →
      (1/2-(ε:ℝ)) * cost (fun i => p i) (incidence O) ≤ cost (fun i => p i) (incidence J)) ∧
      HalfCuts l O J ε (Λ / (ε:ℝ)^20) := by
  let P := cost (fun i => (p i : ℝ)) (incidence O)
  have hp0 : 0 ≤ P := by
    unfold P
    rw [cost_incidence]
    exact Finset.sum_nonneg (fun i _ => hp i)
  let ν := (ε:ℝ)^2 / (16 * O.card)
  have hc : (0 : ℝ) < O.card := by exact_mod_cast Finset.card_pos.mpr hO
  have hν : 0 ≤ ν := by unfold ν; positivity
  have ha : Accurate O (potential (fun i => p i) P ε V)
      (fun U R => (estimated p ε O est U R : ℝ)) (P*ν) := by
    intro U R hU hR hd
    have hdiff := hv.precision U R hU hR hd
    dsimp only
    rw [estimated_cast]
    unfold potential
    change |(_ - P * (est U R : ℝ)) - (_ - P * V U R)| ≤ _
    rw [show ∀ x y z : ℝ, (x-P*y)-(x-P*z) = -(P*(y-z)) by intros; ring,
      abs_neg, abs_mul, abs_of_nonneg hp0]
    exact mul_le_mul_of_nonneg_left hdiff hp0
  obtain ⟨hr,hscore⟩ := path.score ha
    (potential_midpoint O (fun i => p i) hp0 hv.midpoint) (mul_nonneg hp0 hν)
    (Finset.Subset.refl _) (Finset.empty_subset _) (by simp)
  obtain ⟨J,hJ,hresult,hcuts,hpaid⟩ := hfinish R hr
  refine ⟨hr,J,hJ,hresult,?_,hcuts⟩
  intro hΛ
  have herror : 2 * (P * ν) * O.card = P * (ε:ℝ)^2 / 8 := by
    unfold ν
    field_simp
    ring
  rw [herror] at hscore
  simp only [potential, Finset.sum_empty, zero_add, zero_div, add_zero,
    ← cost_incidence] at hscore
  have hinit := mul_le_mul_of_nonneg_left (hv.initial hΛ) hp0
  change (1/2-(ε:ℝ))*P ≤ _
  apply (mul_le_mul_iff_right₀ he).mp
  change (ε:ℝ) * (P / 2) - P * V O ∅ ≤
    (ε:ℝ) * cost (fun i => p i) (incidence R) - P * V ∅ R + P * (ε:ℝ)^2 / 8 at hscore
  change _ ≤ P * _ at hpaid
  linarith only [hpaid,hscore,hinit,mul_nonneg hp0 (sq_nonneg (ε:ℝ))]

variable (M : DenseLP.Machine)

def estimator (hi : Inputs b O l p ε) : Estimate m :=
  let c := cfg M ExecTemplate.build hi
  estimated p ε O (estimate c.tests c.M c.r ε O)

set_option maxHeartbeats 2000000 in
theorem correct (hls : SpannerInput) :
    ∃ Λ₀ : ℕ, 1 ≤ Λ₀ ∧ ∀ {m b : ℕ} {O : Label m} {l : List (Ends m)} {p : QVector m}
    {ε : ℚ} {L : List (Trial m)} {R : Label m} (hi : Inputs b O l p ε),
    (∀ i, 0 ≤ (p i:ℝ)) → Path (estimator M hi) O ∅ L R →
    R ⊆ O ∧ ∃ J ⊆ R, J = retained (cfg M ExecTemplate.build hi).solve ε R ∧ (Λ₀ ≤ b →
      (1/2-(ε:ℝ)) * cost (real p) (incidence O) ≤ cost (real p) (incidence J)) ∧
      HalfCuts l O J ε (b / (ε:ℝ)^20) := by
  obtain ⟨Λ₀,h₀,hroot⟩ := Program.root_bound hls
  refine ⟨Λ₀,h₀,?_⟩
  intro m b O l p ε L R hi hp path
  let P := model hi
  let o := libraryOracles m
  let c := cfg M ExecTemplate.build hi
  have he := hi.2.2.2.2.1
  have hd := Halving.program_data P (setup hi) (fun _ => rfl) (fun _ => rfl)
  have hgls : ∀ U R, P.GLS (signs O R) (free O U) (c.tests U R) :=
    (compiles M hi).gls hd (Halving.coeffs P (rational hi)) (ε := ε) rfl
  have hdkv : ∀ S g, SDP.DKV P (signs O S) g (c.solve S) :=
    ExecTerminal.dkv P (ord hi) hi.2.1 (setup hi) (one_le hi)
  have hc : (((b:ℚ)/ε^20:ℚ):ℝ) = P.C := by push_cast; rfl
  have hM : (c.M:ℝ) = P.M := Presentation.objective_eq (ord hi) (pos hi) he b
  have hr : (c.r:ℝ) = P.radius := Presentation.radius_eq (ord hi) (pos hi) he b
  have hs : P.RootSetup (ord hi) := setup hi
  obtain ⟨g,_,hg⟩ := hs.terminal_setup (one_le hi) hi.2.1
  have hterm := fun S (hS : S ⊆ O) =>
    P.terminal_dkv hg (real p) (positive hi) (normal (O := O) (p := p)) hs.normalized
      (fun _ => rfl) (fun _ => rfl) l (by rw [hs.path]; exact Active.input_energy hi.2.2.1)
      S hS hc (ε := ε) rfl (w := normalized O p) (fun _ => rfl) (hdkv S g)
  refine prize (Λ₀ := Λ₀) (Λ := b) (l := l) (V := P.costScore) (est := estimate c.tests c.M c.r ε O)
    hi.2.1 hp he ?_ path (fun S J => J = retained c.solve ε S) ?_
  · refine ⟨P.canChoose,?_,?_,?_⟩
    · intro hΛ
      have hu : free O O = Finset.univ := by ext; simp [free]
      rw [Program.costScore,hu]
      exact hroot b hΛ P (ord hi) hs rfl _
    · intro U S _ _ _
      have hpos : 0 < ε := by exact_mod_cast he
      have hue : ε ≤ 1/16 := by
        apply (Rat.cast_le (K := ℝ)).mp
        push_cast
        exact hi.2.2.2.2.2
      have hcard : (1:ℚ) ≤ O.card := by exact_mod_cast Finset.card_pos.mpr hi.2.1
      have hv : 0 < ε^2 / (16 * (O.card:ℚ)) := by positivity
      have hv' : ε^2 / (16 * (O.card:ℚ)) ≤ 1/2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have hrat := rational hi
      obtain ⟨a',r',ha',hr',hopt⟩ := (hd S).opt (o.entropy_min O) (hgls U S)
        hrat.2.2.1 hrat.2.2.2.2 hrat.1 _ hv
      have ea : a' = c.M := Rat.cast_injective (α := ℝ) (ha'.trans hM.symm)
      have er : r' = c.r := Rat.cast_injective (α := ℝ) (hr'.trans hr.symm)
      rw [ea,er,min_eq_left hv'] at hopt
      simpa only [Program.costScore,estimate,Rat.cast_div,Rat.cast_pow,Rat.cast_mul,
        Rat.cast_ofNat,Rat.cast_natCast] using hopt
    · intro S hS
      obtain ⟨d,_,hf',ht⟩ := hterm S hS
      exact ⟨_,hf',ht⟩
  · intro S hS
    obtain ⟨d,hd',hf',ht⟩ := hterm S hS
    obtain ⟨hj,hcuts,hpaid⟩ := finish (ε := ε) hp hf'
    refine ⟨_,hj,?_,hcuts,hpaid.trans ht⟩
    apply Finset.filter_congr
    intro i hi
    have hio := hS hi
    simp only [hio, ↓reduceDIte]
    exact iff_of_eq (congrArg (fun x => x < ε) (hd' ⟨i,hio⟩))

end ThinTrees.ExecAdaptive
