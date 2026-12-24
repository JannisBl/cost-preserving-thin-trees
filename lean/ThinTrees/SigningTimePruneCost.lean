module

public import ThinTrees.SigningTimePrune

@[expose] public section

/-! # Cost of reading a history and pruning the resulting quotients

Count the entries accumulated, the capacity and tree scans, the
submodular minimizations, and the graphic independence tests. A
zero-size attempt still pays for reading the history and the rates.
-/

noncomputable section
namespace ThinTrees.Refined
open Finset PackingAlgorithm

variable {n m t q : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  (A : Refined T) (hn : 0 < n) (ht : 0 < t) (H : History A.pool)
  (v : Prices A) (o : A.pool.Solvers q)

def extractionCost (b : ℕ) :=
  ∑ i, let p := mark (A.pool.selected (retained H) i)
       minimizations (o i) (A.pool.H i) b p + (A.pool.projected (retained H) o b i).2

def pruneCost :=
  let s := Fintype.card A.pool.Edge
  let b := v.count hn
  A.q + (ticks n t s + 1)*(n*n+s) + (1+t+s)*s +
    if 1 ≤ b then extractionCost A H o b else 0

def pruneLimit (n t q : ℕ) :=
  let s := t*n
  n + (roundLimit n t+1)*(n*n+s) + (1+t+s)*s +
    (s*t + (s*(t*((q+1)*t*s)) + t*s))

theorem prune_poly {p : ℕ → ℕ} (hp : Time.Poly p) :
    Time.Poly (fun z => pruneLimit z z (p z)) := by
  simp only [pruneLimit]
  repeat' first | exact Time.Poly.id | exact Time.Poly.const _ | exact hp |
    exact round_poly | apply Time.Poly.add | apply Time.Poly.mul

include ht in
theorem extraction_le (valid : ValidHistory H (rounds A.pool)) (hb : 1 ≤ v.count hn) :
    extractionCost A H o (v.count hn) ≤
      t*n*t + (t*n*(t*((q+1)*t*(t*n))) + t*(t*n)) := by
  have hd := (readout H hn valid).2.2.2.2
  have hbt := v.count_le hn ht
  have htot : ∑ i, A.pool.ne i ≤ t*n := by
    simpa [Pool.Edge,Fintype.card_sigma] using A.pool.edge_count
  have hsite (i : Fin A.q) : A.pool.ne i ≤ t*n :=
    (single_le_sum (f := A.pool.ne) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans htot
  have hi (i : Fin A.q) :
      minimizations (o i) (A.pool.H i) (v.count hn) (mark (A.pool.selected (retained H) i))
        ≤ A.pool.ne i*t := by
    refine (minimizations_le _ _ _ _).trans (Nat.mul_le_mul ?_ hbt)
    refine le_trans (sum_le_sum (g := fun _ => 1) ?_) (by simp)
    intro e _
    unfold mark
    split <;> simp
  unfold extractionCost
  simp only [sum_add_distrib]
  apply add_le_add
  · refine le_trans (sum_le_sum fun i _ => hi i) ?_
    rw [← sum_mul]
    exact Nat.mul_le_mul_right _ htot
  refine le_trans (sum_le_sum fun i _ =>
    (A.pool.projected_spec (retained H) o hd (v.supports hn ht hb) hb hbt i).2) ?_
  rw [sum_add_distrib,← mul_sum]
  apply add_le_add _ (Nat.mul_le_mul_left _ htot)
  refine le_trans (sum_le_sum (g := fun i => A.pool.ne i*(t*((q+1)*t*(t*n)))) ?_) ?_
  · intro i _
    have := hsite i
    gcongr
  rw [← sum_mul]
  exact Nat.mul_le_mul_right _ htot

include ht in
theorem pruneCost_le (valid : ValidHistory H (rounds A.pool)) :
    pruneCost A hn H v o ≤ pruneLimit n t q := by
  have hs := A.pool.edge_count
  have hk := rounds_le A.pool
  have hq := A.size
  simp only [pruneCost,pruneLimit,time_eq]
  apply add_le_add
  · gcongr
  split
  · exact extraction_le A hn ht H v o valid (by assumption)
  exact Nat.zero_le _

end ThinTrees.Refined
