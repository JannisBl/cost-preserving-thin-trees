module

public import ThinTrees.ProductLayout

@[expose] public section

/-! # Computing the face product on a rational input

The minimum cuts are shared with the construction of the face
independence oracle. The same trace gives the full factor graphs,
including the injection back to the original labels.
-/

namespace ThinTrees.FaceAlgorithm
open CostLP Decomposition Finset Marginal

variable {n m : ℕ} {G : Graph n m} {z : QVector m}

theorem extraction (L : CutRoutine m) (k : ℕ) (hn : 0 < n) (hk : n ≤ k)
    (hz : real z ∈ G.poly) :
    (Layout.extract (L.build k G z).1).Valid G (real z) := by
  induction k generalizing n z with
  | zero => omega
  | succ k ih =>
    rw [CutRoutine.build]
    split
    · rename_i h
      let U := L.pick G z h
      let p := numbering U.1 U.2
      have ht : Tight G (real z) U.1 := L.pick_tight h
      have h2 := ht.1
      have hlt := ht.2.1
      have hc : U.1ᶜ.card + U.1.card = n := by simp
      have hv : U.1ᶜ.card + 1 < n := by omega
      have hl : real (restrict (G.inside U.1) z) ∈ (quotient G p.left).poly := by
        rw [restrict_real]
        exact p.left_feasible (rank_of_packing treePacking) hn hz ht
      have hr : real (restrict (G.inside U.1)ᶜ z) ∈ (quotient G p.right).poly := by
        rw [restrict_real]
        exact p.right_feasible (rank_of_packing treePacking) hn hz ht
      have hL := ih (n := U.1.card) (by omega) (by omega) hl
      have hR := ih (n := U.1ᶜ.card + 1) (by omega) (by omega) hr
      rw [restrict_real] at hL hR
      exact Layout.valid_join p hn (by omega) hL hR
    · rename_i h
      exact Layout.terminal hn hz (mt (L.found hn hz) h)

def productTrace (D : IntegerCut.Solver) (G : Graph n m) (z : QVector m) :=
  (IntegerCut.routine D m).trace n G z

theorem trace_valid (D : IntegerCut.Solver) (hn : 0 < n) (hz : real z ∈ G.poly) :
    (Layout.extract (productTrace D G z).1).Valid G (real z) := by
  let L := IntegerCut.routine D m
  have hb := built L hn hz le_rfl
  rw [productTrace, (L.traced hb).product]
  exact extraction L n hn le_rfl hz

def prepare (D : IntegerCut.Solver) (G : Graph (n+1) m) (z : QVector m)
    (hz : real z ∈ G.poly) : Product G (real z) :=
  (Layout.extract (productTrace D G z).1).product (by omega) (trace_valid D (by omega) hz)

end ThinTrees.FaceAlgorithm
