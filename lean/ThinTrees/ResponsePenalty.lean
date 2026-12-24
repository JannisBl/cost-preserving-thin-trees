module

public import ThinTrees.ResponseMetric

@[expose] public section

/-! # The entire deficit of each quotient goes to one winning record -/

noncomputable section
namespace ThinTrees.Refined
open Form Finset
variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  {P : Pool T} (R : Panel P)

def ticket (e : P.Edge) := Form.Prices.priceQ (P := P) (fun k i j => R k i j) e

def champion (f : Fin P.q) : Option P.Edge :=
  if h : 0 < P.ne f then
    some ⟨f,greatest (fun i => ticket R ⟨f,i⟩) ⟨0,h⟩ (List.finRange _)⟩
  else none

def prizes (e : P.Edge) : ℚ :=
  if champion R e.1 = some e then (up t 1 4:ℚ) else 0

theorem ticket_eq (e : P.Edge) :
    (ticket R e:ℝ) = price (record P) (gamma t) (asBlocks R) e := by
  rw [ticket,Form.Prices.priceQ,Rat.cast_mul,
    Form.Prices.diagonal_eq _ (asBlocks R (some e)) (fun _ _ => rfl),
    Rat.cast_natCast,(power_parameters t).1]
  rfl

theorem champion_spec (f : Fin P.q) :
    (P.group f = ∅ ∧ champion R f = none) ∨
    ∃ e ∈ P.group f, champion R f = some e ∧
      highest P (price (record P) (gamma t) (asBlocks R)) f = (ticket R e:ℝ) := by
  rw [champion]
  split
  · rename_i h
    let w := fun i => ticket R ⟨f,i⟩
    let u := greatest w ⟨0,h⟩ (List.finRange _)
    have he : (⟨f,u⟩ : P.Edge) ∈ P.group f := by simp [Pool.group]
    refine Or.inr ⟨_,he,rfl,?_⟩
    rw [highest,dite_eq_left (show (P.group f).Nonempty from ⟨_,he⟩)]
    apply le_antisymm
    · refine Finset.sup'_le _ _ (fun e he' => ?_)
      obtain ⟨g,i⟩ := e
      have hfg : g = f := (mem_filter.mp he').2
      subst g
      rw [← ticket_eq]
      exact Rat.cast_le.mpr ((greatest_spec w ⟨0,h⟩ (List.finRange _)).2.2 i (List.mem_finRange _))
    rw [ticket_eq]
    exact le_sup' _ he
  · rename_i h
    refine .inl ⟨eq_empty_of_forall_notMem ?_,rfl⟩
    rintro ⟨g,i⟩ he
    have hgf : g = f := (mem_filter.mp he).2
    subst g
    exact h (Nat.zero_lt_of_lt i.isLt)

def rowQ (L : QMat n) : Row P := ⟨L,prizes R⟩

theorem budget_spec (f : Fin P.q) :
    let w := price (record P) (gamma t) (asBlocks R)
    (∑ e ∈ P.group f, (prizes R e:ℝ)) ≤ allowance t ∧
    (∑ e ∈ P.group f, (prizes R e:ℝ)*w e) = allowance t * highest P w f := by
  intro w
  rcases champion_spec R f with ⟨he,_⟩ | ⟨e,he,hf,hh⟩
  · simp [highest,he]
  have hu (i) (hi : i ∈ P.group f) : (prizes R i:ℝ) = if e = i then (allowance t : ℝ) else 0 := by
    simp [prizes,(mem_filter.mp hi).2,hf,(power_parameters t).2.1]
    split <;> simp
  rw [sum_congr rfl hu, sum_congr rfl (fun i hi => congrArg (· * w i) (hu i hi))]
  rw [ticket_eq] at hh
  simp [ite_mul,he,show highest P w f = w e from hh]

theorem total_prizes :
    let w := price (record P) (gamma t) (asBlocks R)
    (∑ e, (prizes R e:ℝ)*w e) = allowance t * Hstar P w := by
  intro w
  rw [Hstar,Finset.mul_sum,← sum_fiberwise univ (fun e : P.Edge => e.1)]
  exact sum_congr rfl fun f _ => (budget_spec R f).2

theorem row_spec (hn : 0 < n) (ht : 0 < t)
    {X : QMat n} (hx : Safe R X) :
    (rowQ R X).ValidAt ∧ (ScaleOK t → accept R (rowQ R X) = true) := by
  have hu (e : P.Edge) : (prizes R e:ℝ) = 0 ∨ (prizes R e:ℝ) = allowance t := by
    unfold prizes
    split <;> simp [(power_parameters t).2.1]
  have h₁ (e : P.Edge) : Form.Clears 1 (prizes R e) := by
    rcases hu e with h|h
    · rw [h]; exact Form.Clears.zero 1
    rw [h]; exact Form.Clears.nat _ _
  have h₂ (e : P.Edge) : 0 ≤ (prizes R e:ℝ) := by rcases hu e with h|h <;> simp [h]
  have h₃ (e : P.Edge) : (prizes R e:ℝ) ≤ allowance t := by
    rcases hu e with h|h <;> simp [h]
  refine ⟨⟨hx.grid,h₁,hx.symm,h₂,fun f => (budget_spec R f).1,hx.cuts,
    response_norm P (Nat.cast_nonneg _) (Nat.cast_nonneg _) (cap_nn P hn ht)
      hx.symm h₂ h₃ hx.entries (budget_pos T) (budget_bound P hn ht)⟩,fun hs => ?_⟩
  rw [accept_iff]
  have h := hx.gain hs
  rw [gain_cast,← total_prizes R] at h
  exact h

end ThinTrees.Refined
