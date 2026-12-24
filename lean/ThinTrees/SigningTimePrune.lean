module

public import ThinTrees.SigningTimeCount
public import ThinTrees.SigningTimeMean
public import ThinTrees.SigningTimeRestrict

@[expose] public section

/-! # A completed history becomes a concrete candidate for signing

Compute the average and all penalties over the scheduled rational
rows. Restrict each quotient to the computed disjoint trees of the
positive common size. Zero size is an ordinary failed attempt.
-/

noncomputable section
namespace ThinTrees.Refined
open Form Frame.Elimination FaceAlgorithm
variable {n m t q : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  (A : Refined T) (hn : 0 < n) (ht : 0 < t) (H : History A.pool)
  (valid : ValidHistory H (rounds A.pool)) (v : Prices A) (o : A.pool.Solvers q)

include hn valid in
theorem controls_pruned {b : ℕ} (Q : A.pool.Restriction (retained H) b) :
    Q.Q.Controls (castM (exactMean H)) := by
  obtain ⟨_,hL,hcut,hdom,_⟩ := readout H hn valid
  refine ⟨hL,hcut,fun e => ?_⟩
  obtain ⟨f,hf,heq⟩ := Q.kept e
  rw [heq]
  have hγ : (t:ℝ)^(1/12:ℝ) ≤ gamma t := Nat.le_ceil _
  have haux := (record_psd A.pool f).smul
    (show 0 ≤ (gamma t : ℝ)/2 - (t:ℝ)^(1/12:ℝ)/2 by linarith)
  have hsum := (hdom f hf).add haux
  rw [sub_smul] at hsum
  unfold record at hsum
  convert hsum using 1
  abel

def pruned (A : Refined T) (hn : 0 < n) (ht : 0 < t) (H : History A.pool)
    (valid : ValidHistory H (rounds A.pool)) (v : Prices A) (o : A.pool.Solvers q)
    (hb : 1 ≤ v.count hn) : Candidate T width :=
  let h := readout H hn valid
  let hu := v.count_le hn ht
  let Q := A.pool.project (retained H) o h.2.2.2.2 (v.supports hn ht hb) hb hu
  ⟨v.count hn,hb,hu,Q.Q,Q.count.le.trans A.size,exactMean H,h.1,
    controls_pruned A hn H valid Q⟩

def pruneHistory (A : Refined T) (hn : 0 < n) (ht : 0 < t) (H : History A.pool)
    (valid : ValidHistory H (rounds A.pool)) (v : Prices A) (o : A.pool.Solvers q) :
    Option (Candidate T width) :=
  if hb : 1 ≤ v.count hn then some (pruned A hn ht H valid v o hb) else none

theorem pruneHistory_spec (hs : 205 * rate t ≤ 1/4) :
    ∃ C, pruneHistory A hn ht H valid v o = some C ∧ (t:ℝ)-205*(t:ℝ)^(7/8:ℝ) ≤ C.b := by
  have hb := v.count_pos hn ht hs
  exact ⟨pruned A hn ht H valid v o hb,by rw [pruneHistory,dite_eq_left hb],
    v.count_lower hn ht⟩

end ThinTrees.Refined
