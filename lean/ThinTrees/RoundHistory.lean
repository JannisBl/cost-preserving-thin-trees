module

public import ThinTrees.RoundProgram

@[expose] public section

/-! # Rational payoff check and invariants of the matrix loop -/

noncomputable section
namespace ThinTrees.Refined
open Matrix Form Form.Taylor Finset

variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
    {P : Pool T}

def Row.ValidAt (r : Row P) :=
  Valid (record P) (gamma t) (allowance t) (budget T) P.group ground T.load r.real r.cost

def ValidHistory (H : History P) (j : ℕ) :=
  ∀ i < j, (H i).ValidAt ∧
    15*(margin n/budget T)/16 ≤ payoff (past P H i)
      ((budget T)⁻¹ • response (record P) (gamma t) (H i).real (H i).cost)

def asBlocks (Q : Panel P) : Blocks P := fun k => (Q k).map (fun z => (z:ℝ))

def productTrace (Q : Panel P) (r : Row P) :=
  ∑ k, (Q k * r.blocks k).trace

def accept (Q : Panel P) (r : Row P) : Bool :=
  decide ((1:ℚ)/(10*(n+1:ℚ)^2) ≤ productTrace Q r)

theorem productTrace_cast (Q : Panel P) (r : Row P) :
    (productTrace Q r:ℝ) =
      ∑ k, (asBlocks Q k * block (record P) (gamma t) r.real r.cost k).trace := by
  have hb (k : Option P.Edge) (i j : Fin n) : (r.blocks k i j:ℝ) =
      block (record P) (gamma t) r.real r.cost k i j := by
    have h := blocks_eq P r (i,k) (j,k)
    simpa [response] using h
  simp only [productTrace,Matrix.trace,diag_apply,Matrix.mul_apply,asBlocks,
    Matrix.map_apply,Rat.cast_sum,Rat.cast_mul,hb]

theorem accept_iff (Q : Panel P) (r : Row P) :
    accept Q r = true ↔ margin n ≤
      (totalTest (asBlocks Q) * r.real).trace -
        (∑ e, price (record P) (gamma t) (asBlocks Q) e) +
        ∑ e, r.cost e * price (record P) (gamma t) (asBlocks Q) e := by
  rw [accept,decide_eq_true_eq,← price_identity,← productTrace_cast,margin]
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  rfl

theorem state_spec {H : History P} {j : ℕ} (hj : j ≤ rounds P) (h : ValidHistory H j) :
    (past P H j).IsHermitian ∧ InRange (past P H j) (margin n / budget T / 4 * rounds P) := by
  have hh (i : ℕ) (hi : i < j) :
      (response (record P) (gamma t) (H i).real (H i).cost).IsHermitian :=
    response_hermitian (record_psd P) (h i hi).1.symmetric _ _
  constructor
  · unfold past state
    apply Matrix.IsHermitian.smul _ (star_trivial _)
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact sum_congr rfl fun i hi => (hh i (mem_range.mp hi)).eq
  have := budget_pos T
  exact state_range (by unfold margin; positivity) hj hh (fun i hi => (h i hi).1.norm_bound)

theorem actual_panel (H : History P) (j : ℕ) :
    asBlocks (panel P H j) =
      normalized (partialExp (past P H j) (margin n / budget T / 4 * rounds P)
        (firstOrder n t (rounds P))) := by
  funext e
  ext i l
  exact panel_eq P H j e i l

theorem panel_test (hn : 0 < n) {H : History P} {j : ℕ} (hj : j ≤ rounds P)
    (h : ValidHistory H j) : Test (asBlocks (panel P H j)) := by
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  obtain ⟨hh,hr⟩ := state_spec hj h
  have hs := (first_spec P).2.1
  rw [actual_panel]
  exact normalized_test (partial_psd hh hr hs) (partial_trace_pos hh hr hs)

theorem pass_payoff (hn : 0 < n) {H : History P} {j : ℕ} (hj : j < rounds P)
    (h : ValidHistory H j) {r : Row P} (hv : r.ValidAt) (hp : accept (panel P H j) r = true) :
    15*(margin n/budget T)/16 ≤ payoff (past P H j)
      ((budget T)⁻¹ • response (record P) (gamma t) r.real r.cost) := by
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  obtain ⟨hh,hr⟩ := state_spec hj.le h
  have hs := (first_spec P).2.1
  have hprice := (accept_iff _ _).mp hp
  rw [actual_panel] at hprice
  have hg := (response_hermitian (record_psd P) hv.symmetric (gamma t) r.cost).smul
    (show IsSelfAdjoint (budget T)⁻¹ from star_trivial _)
  have he := (abs_le.mp (payoff_error hh hr hs hg hv.norm_bound)).2
  let X := partialExp (past P H j) (margin n / budget T / 4 * rounds P)
    (firstOrder n t (rounds P))
  have ht : margin n / budget T ≤
      (X * ((budget T)⁻¹ • response (record P) (gamma t) r.real r.cost)).trace / X.trace := by
    rw [response,normalized_payoff,price_identity,div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hprice (inv_nonneg.mpr (budget_pos T).le)
  unfold X at ht
  linarith only [ht,he]

theorem ValidHistory.extend (hn : 0 < n) {H : History P} {j : ℕ} (hj : j < rounds P)
    (h : ValidHistory H j) {r : Row P} (hv : r.ValidAt) (hp : accept (panel P H j) r = true) :
    ValidHistory (Function.update H j r) (j+1) := by
  intro i hi
  have he : past P (Function.update H j r) i = past P H i := by
    unfold past state
    congr 1
    exact sum_congr rfl fun k hk => by
      dsimp only
      rw [Function.update_of_ne (by have := mem_range.mp hk; omega : k ≠ j)]
  rw [he]
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hlt
  · rw [Function.update_self]
    exact ⟨hv,pass_payoff hn hj h hv hp⟩
  rw [Function.update_of_ne hlt.ne]
  exact h i hlt

end ThinTrees.Refined
