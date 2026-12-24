module

public import ThinTrees.RootOrder
public import ThinTrees.RootProgram

@[expose] public section

/-! # The finite grids and dyadic bins for an active list of symbols -/

noncomputable section

namespace ThinTrees.Midpoint.Program

variable {E : Type} [Fintype E]

def gridSet (p : E → ℝ) (A ε : ℝ) : Set (E × ℕ) :=
  {a | inGrid (p a.1) A ε a.2}

def binSet (p : E → ℝ) (A : ℝ) : Set ℝ := {l | inBins p A l}

/-- All rows end once the common multiplier reaches 2A. -/
theorem finite_grid {p : E → ℝ} {A ε : ℝ} (hp : ∀ e, 0 < p e)
    (hA : 0 < A) (hε : 0 < ε) : (gridSet p A ε).Finite := by
  have hd : 1 < 1 + ε^2/A/1000 := by
    have : 0 < ε^2/A/1000 := by positivity
    linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2*A) hd
  refine (Set.finite_univ.prod (Set.finite_Iic n)).subset ?_
  rintro ⟨e, i⟩ hi
  refine ⟨Set.mem_univ _, ?_⟩
  change i ≤ n
  rcases (show inGrid (p e) A ε i from hi) with rfl | hr
  · omega
  by_contra hgt
  have hpow := hn.trans_le (pow_le_pow_right₀ hd.le (show n ≤ i-1 by omega))
  have hle : 2 * p e < geometric (p e) A ε (i - 1) :=
    calc
      _ = p e / A * (2*A) := by field_simp
      _ < _ := mul_lt_mul_of_pos_left hpow (div_pos (hp e) hA)
  exact hle.not_ge hr.le

theorem finite_bins {p : E → ℝ} {A : ℝ} (hp : ∀ e, 0 < p e)
    (hA : 0 < A) : (binSet p A).Finite := by
  have htwo : (1 : ℝ) < 2 := by norm_num
  have hex (e : E) : ∃ k : ℤ, (2:ℝ)^k ≤ p e / (2*A) / 2 := by
    have := hp e
    obtain ⟨k, hk, _⟩ := exists_mem_Ico_zpow (by positivity : 0 < p e / (2*A) / 2) htwo
    exact ⟨k, hk⟩
  choose k hk using hex
  refine (Set.finite_iUnion (fun e => (Set.finite_Icc (k e) 1).image
    (fun i : ℤ => (2:ℝ)^i))).subset ?_
  rintro l ⟨_, ⟨n, rfl⟩, e, w, hw, hw', hpw, h2⟩
  apply Set.mem_iUnion.mpr
  refine ⟨e, n, ⟨?_, ?_⟩, rfl⟩
  · exact (zpow_le_zpow_iff_right₀ htwo).mp
      (by linarith only [hk e, hpw, hw'])
  · exact (zpow_le_zpow_iff_right₀ htwo).mp (by rw [zpow_one]; exact hw.trans h2)

theorem grid_max {p A ε : ℝ} (hp' : p ≤ 1) (hA : 1 ≤ A)
    (he : 0 < ε) (hu : ε ≤ 1/16) {i : ℕ} (hi : inGrid p A ε i) :
    geometric p A ε i ≤ 4 := by
  have ha : 0 < A := by linarith
  cases i with
  | zero =>
    simp only [geometric, pow_zero, mul_one]
    rw [div_le_iff₀ ha]
    linarith
  | succ i =>
    have hprev : geometric p A ε i < 2 * p := hi.resolve_left (Nat.succ_ne_zero _)
    have hfac : 1 + ε^2/A/1000 ≤ 2 := by
      have hq : ε^2/A ≤ 1 := by
        rw [div_le_iff₀ ha]
        nlinarith
      linarith
    rw [geometric, pow_succ, ← mul_assoc]
    have h₁ : 0 < 1 + ε^2/A/1000 := by positivity
    exact (mul_le_mul (hprev.le.trans (show 2*p ≤ 2 by linarith)) hfac h₁.le
      (by norm_num)).trans (by norm_num)

variable {m : ℕ} {O : Finset (Fin m)}

/-- Each row and each bin occurs exactly once. This also bounds the
indices and the size of the actual presentation sent to the solvers. -/
def ExactRows {E G B : Type} (P : Program (E × Bool) E G B) : Prop :=
  ∃ (rows : G ≃ ↥(gridSet P.p P.A P.ε)) (bins : B ≃ ↥(binSet P.p P.A)),
    (∀ g, P.edge g = (rows g).val.1 ∧
      P.q g = geometric (P.p (P.edge g)) P.A P.ε (rows g).val.2) ∧
    (∀ b, P.t b = P.ε / (4 * P.A * (bins b).val))

/-- Construct the full normalized relaxation, using the first grid value at
or above 2p as the last row. All scales and rows are indexed by finite types. -/
theorem active_with_scales (ord : Active.Order O) (p : ↥O → ℝ) (hp : ∀ e, 0 < p e)
    (hnorm : ∑ e, p e = 1) (ε : ℝ) (he : 0 < ε) (hu : ε ≤ 1 / 16) (Λ : ℕ) :
    ∃ (G B : Type) (_ : Fintype G) (_ : Fintype B) (P : Program (↥O × Bool) ↥O G B),
      P.RootSetup ord ∧ P.p = p ∧ P.ε = ε ∧ P.C = Λ / ε^20 ∧
      (∀ e, P.left e = (e, false)) ∧ (∀ e, P.right e = (e, true)) ∧
      P.ExactRows := by
  let A := 4 / ε^2
  have hA : 0 < A := by unfold A; positivity
  let G := ↥(gridSet p A ε)
  let B := ↥(binSet p A)
  let P : Program (↥O × Bool) ↥O G B := {
    left e := (e, false)
    right e := (e, true)
    path := Active.path ord
    ε := ε
    C := Λ / ε^20
    p := p
    edge a := a.val.1
    q a := geometric (p a.val.1) A ε a.val.2
    t b := ε / (4 * A * b.val)
    eps_pos := he
    coeff_nn := by positivity
    prize_nn e := (hp e).le
    grid_pos a := by have := hp a.val.1; unfold geometric; positivity
    grid_min a := by
      have h1 : 1 ≤ 1 + ε^2/A/1000 := le_add_of_nonneg_right (by positivity)
      change p a.val.1 ≤ A * geometric (p a.val.1) A ε a.val.2
      unfold geometric
      rw [← mul_assoc, mul_div_cancel₀ _ hA.ne']
      exact le_mul_of_one_le_right (hp _).le (one_le_pow₀ h1)
    bin_nn b := by
      have hpos : 0 < b.val := b.property.1
      positivity }
  refine ⟨G, B, (finite_grid hp hA he).fintype, (finite_bins hp hA).fintype, P,
    ⟨hu, hp, hnorm, ?_, ?_, ?_, ?_, rfl⟩, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, ?_⟩
  · intro e i hi
    exact ⟨⟨(e, i), hi⟩, rfl, rfl⟩
  · intro l hl
    exact ⟨⟨l, hl⟩, rfl⟩
  · intro a
    have hp' : p a.val.1 ≤ 1 := by
      rw [← hnorm]
      exact Finset.single_le_sum (fun i _ => (hp i).le) (Finset.mem_univ _)
    have ha : 1 ≤ A := by
      rw [show A = 4/ε^2 from rfl, le_div_iff₀ (by positivity)]
      nlinarith
    exact grid_max hp' ha he hu a.property
  · intro b
    change 0 < ε / (4*A*b.val)
    have hb : 0 < b.val := b.property.1
    positivity

  · exact ⟨Equiv.refl _,Equiv.refl _,fun _ => ⟨rfl,rfl⟩,fun _ => rfl⟩

theorem active_program (ord : Active.Order O) (p : ↥O → ℝ) (hp : ∀ e, 0 < p e)
    (hnorm : ∑ e, p e = 1) (ε : ℝ) (he : 0 < ε) (hu : ε ≤ 1 / 16) (Λ : ℕ) :
    ∃ (G B : Type) (_ : Fintype G) (_ : Fintype B) (P : Program (↥O × Bool) ↥O G B),
      P.RootSetup ord ∧ P.p = p ∧ P.ε = ε ∧ P.C = Λ / ε^20 ∧
      (∀ e, P.left e = (e, false)) ∧ (∀ e, P.right e = (e, true)) := by
  obtain ⟨G,B,fG,fB,P,h,hp',he',hc,hl,hr,_⟩ :=
    active_with_scales ord p hp hnorm ε he hu Λ
  exact ⟨G,B,fG,fB,P,h,hp',he',hc,hl,hr⟩

end ThinTrees.Midpoint.Program
