module

public import ThinTrees.Discrepancy
public import ThinTrees.FrameTimePrecision

@[expose] public section

/-! # The deterministic signing query

The discrepancy solver sees only rational coordinates. Its guarantee
holds for every valid variance bound, so neither a real norm nor the
analytical error parameter is an input. The coordinates determine the
rational symmetric rank-one matrices by outer products.
-/

noncomputable section
namespace ThinTrees.Discrepancy
open ThinTrees.Frame Finset

variable {E D : Type} [Fintype E] [Fintype D]

def variance (z : E → D → ℝ) (σ : ℝ) : Prop :=
  0 ≤ σ ∧ ∀ y, ∑ e, (z e ⬝ᵥ z e) * (z e ⬝ᵥ y)^2 ≤ σ * (y ⬝ᵥ y)

def discrepancy (v : E → D → ℝ) (plus : Finset E) (c : ℝ) : Prop :=
  ∀ y, |2 * (∑ e ∈ plus, (v e ⬝ᵥ y)^2) - ∑ e, (v e ⬝ᵥ y)^2| ≤ c * (y ⬝ᵥ y)

def realVec (q : E → D → ℚ) : E → D → ℝ := fun e i => q e i

structure Signer (E D : Type) [Fintype E] [Fintype D] where
  run : (E → D → ℚ) → Finset E
  spec (q : E → D → ℚ) (σ : ℝ) : variance (realVec q) σ →
    discrepancy (realVec q) (run q) (40 * Real.sqrt σ)

/-- Eliminating the analytic bound from the interface requires only
closedness, since the feasible bounds are nonnegative. -/
theorem signer_exists (ej : EJ) : Nonempty (Signer E D) := by
  classical
  have aux (q : E → D → ℚ) : ∃ plus, ∀ σ, variance (realVec q) σ →
      discrepancy (realVec q) plus (40 * Real.sqrt σ) := by
    let z := realVec q
    let S := {σ | variance z σ}
    by_cases hn : S.Nonempty
    · have hb : BddBelow S := ⟨0,fun _ h => h.1⟩
      have hc : IsClosed S := by
        simp only [S,variance,Set.ofPred_and,Set.ofPred_forall]
        apply IsClosed.inter isClosed_Ici
        exact isClosed_iInter fun y => isClosed_le continuous_const
          (continuous_id.mul continuous_const)
      have hs : variance z (sInf S) := hc.csInf_mem hn hb
      obtain ⟨plus,hplus⟩ := ej E D q _ hs.1 hs.2
      exact ⟨plus,fun σ hσ y => (hplus y).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (csInf_le hb hσ)) (by norm_num))
        (dot_nn y))⟩
    exact ⟨∅,fun σ hσ => (hn ⟨σ,hσ⟩).elim⟩
  choose f hf using aux
  exact ⟨⟨f,hf⟩⟩

def digits (b m d : ℕ) := Nat.clog 2 (100*b^2*(1+m)*(1+d))

theorem digits_le (b m d : ℕ) : digits b m d ≤ 100*b^2*(1+m)*(1+d) :=
  Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le

theorem digits_spec {b : ℕ} (hb : 1 ≤ b) (m d : ℕ) :
    (1/2:ℝ)^digits b m d ≤ (1/(b:ℝ)^2) / (100*(1+m)) / (1+d) := by
  have h : (100:ℝ)*b^2*(1+m)*(1+d) ≤ 2^digits b m d :=
    by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (100*b^2*(1+m)*(1+d))
  rw [one_div,inv_pow]
  field_simp
  linarith

def query (v : E → D → Expr) (b : ℕ) : E → D → ℚ :=
  fun e i => (v e i).evaluate (digits b (Fintype.card E) (Fintype.card D))

def exactVec (v : E → D → Expr) : E → D → ℝ := fun e i => (v e i).value

theorem query_bits (v : E → D → Expr) (b : ℕ) :
    let k := digits b (Fintype.card E) (Fintype.card D) + 2
    (∀ e i, Sized k (query v b e i)) ∧
    (∀ e i j, Sized (2*k) (query v b e i * query v b e j)) := by
  intro k
  have h (e i) : Sized k (query v b e i) := coordinate_bits _ _ _
  exact ⟨h,fun e i j => by rw [two_mul]; exact (h e i).mul (h e j)⟩

theorem query_spec {v : E → D → Expr} {b : ℕ} (hb : 1 ≤ b)
    (hv : ∀ y, ∑ e, (exactVec v e ⬝ᵥ y)^2 ≤ y ⬝ᵥ y) :
    let z := realVec (query v b)
    let δ := 1 / (b:ℝ)^2
    (∀ e, z e ⬝ᵥ z e ≤ exactVec v e ⬝ᵥ exactVec v e + δ) ∧
    (∀ y, ∑ e, |(z e ⬝ᵥ y)^2 - (exactVec v e ⬝ᵥ y)^2| ≤ δ * (y ⬝ᵥ y)) := by
  let n := (Fintype.card E : ℝ)
  let d := (Fintype.card D : ℝ)
  let δ := 1/(b:ℝ)^2
  let τ := δ/(100*(1+n))
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hδ : 0 < δ := by unfold δ; positivity
  have ht : 0 < τ := by unfold τ; positivity
  have ht' : τ ≤ 1 := by
    have hb' : 1 ≤ (b:ℝ) := by exact_mod_cast hb
    exact (div_le_self hδ.le (by linarith : 1 ≤ 100*(1+n))).trans
      (div_le_self (by norm_num) (one_le_pow₀ hb'))
  have he : 100*(1+n)*τ ≤ δ := by
    rw [mul_comm,← le_div_iff₀ (by positivity)]
  let w := exactVec v
  let z := realVec (query v b)
  have hunit (e) : w e ⬝ᵥ w e ≤ 1 := by
    have hh : (w e ⬝ᵥ w e)^2 ≤ w e ⬝ᵥ w e :=
      (single_le_sum (f := fun i => (w i ⬝ᵥ w e)^2)
        (fun _ _ => sq_nonneg _) (mem_univ e)).trans (hv _)
    nlinarith
  have hq (e i) : |z e i - w e i| ≤ τ/(1+d) := by
    have hi : w e i ^ 2 ≤ w e ⬝ᵥ w e := by
      rw [sq]
      exact single_le_sum (f := fun j => w e j * w e j)
        (fun _ _ => mul_self_nonneg _) (mem_univ i)
    exact ((v e i).evaluate_error (show w e i ^ 2 ≤ 4 by linarith [hunit e])
      _).trans (digits_spec hb (Fintype.card E) (Fintype.card D))
  have hpert (e : E) : z e ⬝ᵥ z e ≤ w e ⬝ᵥ w e + 3 * τ ∧
      ∀ y, |(z e ⬝ᵥ y)^2 - (w e ⬝ᵥ y)^2| ≤ 3 * τ * (y ⬝ᵥ y) := by
    apply perturb ht ht' (hunit e)
    calc
      _ ≤ ∑ _i : D, (τ / (1+d))^2 := by
        refine sum_le_sum fun i _ => ?_
        rw [← sq,sq_le_sq,abs_of_pos (show 0 < τ / (1+d) by positivity)]
        exact hq e i
      _ = d * (τ / (1+d))^2 := by simp [d]
      _ ≤ τ^2 := by field_simp; nlinarith
  have hm : 0 ≤ n*τ := mul_nonneg hn ht.le
  refine ⟨fun e => (hpert e).1.trans ?_,fun y => ?_⟩
  · exact add_le_add le_rfl (show 3*τ ≤ δ by linarith only [he,ht,hm])
  calc
    _ ≤ ∑ _e : E, 3 * τ * (y ⬝ᵥ y) := sum_le_sum fun e _ => (hpert e).2 y
    _ = (n * (3 * τ)) * (y ⬝ᵥ y) := by simp [n,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (show n * (3*τ) ≤ δ by linarith only [he,ht,hm]) (dot_nn y)

end ThinTrees.Discrepancy
