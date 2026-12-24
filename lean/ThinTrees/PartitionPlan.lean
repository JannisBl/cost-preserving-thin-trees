module

public import ThinTrees.PartitionTransfer
public import ThinTrees.TransferMaximum

@[expose] public section

/-! # Maximum partition on the explicit copy ground set

The only queries are independence tests on copies. The transfer proof
counts the uses of each original label. Numbering those uses in forest
order makes the output parts pairwise disjoint.
-/

namespace ThinTrees.PackingAlgorithm.Partial.Sim
open MoveSearch Finset Copies

variable {m R C q Q : ℕ} (o : Optimizer m R C q)

def plan (b : ℕ) (c : Fin m → ℕ) : Plan (Finset (Edge c)) Bool (Parts c b) :=
  if b = 0 ∨ Fintype.card (Edge c) = 0 then .done (fun _ => ∅)
  else ((transfer o b c).translate (query c)).bind fun V => .done (allocate c V)

/-- One initial target, one test per destination for each copy,
and one final greedy scan per forest. -/
def partitionAllowance (m R copies q : ℕ) :=
  (q+1)*(R*m) + (copies*(R*((q+1)*(R*m))) + R*m)

def explicit (hQ : partitionAllowance m R (m*C) q ≤ Q) : Explicit m R C Q where
  plan := plan o
  spec := by
    intro n G hg b hb c hc test ht
    by_cases hz : b = 0 ∨ Fintype.card (Edge c) = 0
    · simp only [plan,ite_eq_left hz,Plan.run,Plan.cost]
      refine ⟨⟨?_,?_⟩,?_,Nat.zero_le _,fun _ => trivial⟩
      · intro i a ha
        exact (notMem_empty _ ha).elim
      · intro i j _
        exact disjoint_empty_left _
      · intro W _
        rcases hz with h|h
        · subst b
          simp
        exact sum_le_sum fun i _ => ((card_le_univ (W i)).trans h.le).trans (Nat.zero_le _)
    have hb' := Nat.pos_of_ne_zero (fun h => hz (.inl h))
    obtain ⟨hp,hm⟩ := transfer_optimal o hg hb hb' hc
    obtain ⟨hr,hcost⟩ := transfer_spec o hg hb hc (agrees ht)
    have hc' : ∑ i, c i ≤ m*C := by
      simpa using (sum_le_sum (s := univ) (g := fun _ => C) fun i _ => hc i)
    have ht' := Plan.cost_translate (query c) (transfer o b c) test 1 (fun _ => le_rfl)
    rw [mul_one] at ht'
    simp only [plan,ite_eq_right hz,Plan.run_bind,Plan.run_translate,Plan.run,hr,
      Plan.cost_bind,Plan.cost,add_zero]
    refine ⟨hp,hm,ht'.trans (hcost.trans (le_trans ?_ hQ)),fun h => (hz h).elim⟩
    unfold partitionAllowance
    gcongr

end ThinTrees.PackingAlgorithm.Partial.Sim
