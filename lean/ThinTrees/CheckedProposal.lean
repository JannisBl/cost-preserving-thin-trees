module

public import ThinTrees.CheckedRestart
public import ThinTrees.SigningTimeProposals

@[expose] public section

/-! # The candidate supplied to the guarded signing algorithm

The largeness predicate occurs only in the proof of success. All
comparisons made by the driver are integer or rational comparisons.
-/

noncomputable section
namespace ThinTrees.Refined.Proposal
open FaceAlgorithm Filter Frame.Elimination
variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m}
    {q : ℕ → ℕ}

def single (T : Pack G x t) (hn : ¬ 0 < n) (ht : 0 < t) :
    {C : Candidate T width // C.b = t} := by
  obtain rfl : n = 0 := by omega
  let Q : Bundle T t := {
    q := 0
    nv := Fin.elim0
    ne := Fin.elim0
    H := fun i => Fin.elim0 i
    label := fun e => Fin.elim0 e.1
    packed := fun i => Fin.elim0 i
    subset := by
      intro w hw
      rw [Fintype.sum_sigma]
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      exact Finset.sum_nonneg fun e _ => mul_nonneg (Nat.cast_nonneg _) (hw e)
    glue := by
      intro U _
      let W := T ⟨0,ht⟩
      have hW : W.val = ∅ := Finset.card_eq_zero.mp (Frame.tree_card G W.property.1)
      exact ⟨W.val,W.property,by simp [hW]⟩
  }
  have hz : castM (0 : Matrix (Fin 0) (Fin 0) ℚ) = 0 := by ext i; exact Fin.elim0 i
  refine ⟨⟨t,ht,le_rfl,Q,le_rfl,0,?_,?_⟩,rfl⟩
  · exact ⟨1,by decide,Nat.one_le_pow _ _ (by decide),fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  rw [hz]
  refine ⟨Matrix.PosSemidef.zero,?_,fun e => Fin.elim0 e.1⟩
  intro s
  simpa using mul_nonneg (by norm_num : (0:ℝ) ≤ 22) (T.nonneg s)

variable (D : CostLP.IntegerCut.Solver) (S : Solvers q) (lp : Site.Demand.Table.Solver)

def propose (T : Pack G x t) : Option (Candidate T width) :=
  if he : gate t = true then
    let h := (gate_iff t).mp he
    if hn : 0 < n then (start D S lp hn h T).value S hn h
    else some (single T hn h.pos).val
  else none

def pipeline (G : Graph (n+1) m) : Proposals G width :=
  fun _ _ _ T => propose D S lp T

theorem propose_spec (T : Pack G x t) (hf : Favorable t) :
    ∃ C, propose D S lp T = some C ∧ (t:ℝ) - 205*(t:ℝ)^(7/8:ℝ) ≤ C.b := by
  rw [propose,dite_eq_left ((gate_iff _).mpr hf.gate)]
  dsimp only
  split
  · exact Plan.value_spec S _ _ _ hf
  rename_i hn
  refine ⟨_,rfl,?_⟩
  rw [(single T hn hf.gate.pos).property]
  exact sub_le_self _ (by positivity)

theorem cutoff :
    ∃ τ, ∀ {n m : ℕ} (G : Graph (n+1) m) (D : CostLP.IntegerCut.Solver)
      (S : Solvers q) (lp : Site.Demand.Table.Solver), Near (pipeline D S lp G) τ 205 := by
  obtain ⟨τ,hτ⟩ := eventually_atTop.mp favorable
  exact ⟨τ,fun {_ _} _ D S lp _ _ t ht T => propose_spec D S lp T (hτ t ht.le)⟩

end ThinTrees.Refined.Proposal
