module

public import ThinTrees.PartitionPlan
public import ThinTrees.MatroidPartition
public import ThinTrees.IntegerSFM
public import ThinTrees.SFMOracles

@[expose] public section

/-! # A polynomial maximum graphic matroid partition routine

All rank minimizations use the same verified integer submodular
minimizer. The bound depends on the number of labels, the number of
parts, and the upper bound on the number of explicit copies.
-/

noncomputable section
namespace ThinTrees.MatroidPartition
open PackingAlgorithm PackingAlgorithm.Partial.Sim MoveSearch

def rankSolver (m R C : ℕ) :
    Optimizer m R C (SFM.queries (m+((R+C)*m).size+1)) where
  plan := SFM.minimize m ((R+C)*m).size
  minimizes := PrizeAlgorithm.NumericalOracles.bounded SFM.minimize SFM.minimizes _

def partitionBound (s : ℕ) :=
  partitionAllowance s s s (SFM.queries (s+(s*s+s)+1))

theorem partitionBound_poly : Time.Poly partitionBound := by
  have hq : Time.Poly (fun s => SFM.queries (s+(s*s+s)+1)) :=
    SFM.queries_poly.comp (.add (.add .id (.add (.mul .id .id) .id)) (.const 1))
  have ht := (hq.add (.const 1)).mul (.mul .id .id)
  exact ht.add ((Time.Poly.id.mul (.mul .id ht)).add (.mul .id .id))

theorem allowance_le (m R C : ℕ) :
    partitionAllowance m R (m*C) (SFM.queries (m+((R+C)*m).size+1)) ≤ partitionBound (m+R+m*C) := by
  let s := m+R+m*C
  have hm : m ≤ s := by unfold s; omega
  have hr : R ≤ s := by unfold s; omega
  have hc : m*C ≤ s := by unfold s; omega
  have he : ((R+C)*m).size ≤ s*s+s := by
    apply le_trans (Nat.size_le.mpr Nat.lt_two_pow_self)
    rw [add_mul,mul_comm C]
    exact Nat.add_le_add (Nat.mul_le_mul hr hm) hc
  have hq := SFM.queries_poly.mono (Nat.add_le_add_right (Nat.add_le_add hm he) 1)
  change _ ≤ partitionAllowance s s s (SFM.queries (s+(s*s+s)+1))
  unfold partitionAllowance
  gcongr

/-- A closed implementation of the explicit-copy interface. -/
def verified : MatroidPartition where
  queries := partitionBound
  poly := partitionBound_poly
  solve m R C := explicit (rankSolver m R C) (allowance_le m R C)

end ThinTrees.MatroidPartition
