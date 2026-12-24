module

public import ThinTrees.CommonBound

@[expose] public section

/-! # Use the same integer submodular minimization procedure in both sections

The packing rank objective has absolute value at most (r+c)d on a
ground set of size d. Calling the prize routine's minimizer at k=r+c
therefore suffices. This removes the independent rank-solver assumption.
-/

namespace ThinTrees.FaceAlgorithm
open PrizeAlgorithm PackingAlgorithm

variable {q : ℕ → ℕ} (o : ∀ d, Oracles d) (h : ∀ d, RankQueries (o d) q)

def packingSize (N : ℕ) := N*N + 2*(N+(2*N*N+1))*(N*N) + 1

theorem packingSize_poly : Time.Poly packingSize := by
  unfold packingSize
  repeat' first | exact Time.Poly.id | exact Time.Poly.const _ |
    apply Time.Poly.add | apply Time.Poly.mul

def packingBudget (q : ℕ → ℕ) (N : ℕ) := q (packingSize N)

theorem packingBudget_poly (hq : Time.Poly q) : Time.Poly (packingBudget q) :=
  hq.comp packingSize_poly

def rankAt (hq : Time.Poly q) (N d r c : ℕ)
    (hd : d ≤ N*N) (hr : r ≤ N) (hc : c ≤ 2*N*N+1) :
    Optimizer d r c (packingBudget q N) := by
  have hl : (o d).queries (r+c) ≤ packingBudget q N := by
    refine (h d (r+c)).trans (hq.mono ?_)
    have hs : (2*(r+c)*d).size ≤ 2*(r+c)*d := Nat.size_le.mpr Nat.lt_two_pow_self
    unfold packingSize
    exact Nat.succ_le_succ (Nat.add_le_add hd (hs.trans (Nat.mul_le_mul
      (Nat.mul_le_mul_left 2 (Nat.add_le_add hr hc)) hd)))
  have hb : (((r+c)*d:ℕ):ℤ) ≤ ((2*(r+c)*d:ℕ):ℤ) := by
    exact_mod_cast Nat.mul_le_mul_right d (show r+c ≤ 2*(r+c) by omega)
  have hm := (o d).rank_min (r+c)
  exact ⟨(o d).searcher (r+c),⟨fun f hs hw => hm.correct f hs (fun i => (hw i).trans hb),
    fun f hs hw => (hm.calls f hs (fun i => (hw i).trans hb)).trans hl⟩,none⟩

include h in
theorem shared_rank (hq : Time.Poly q) : RankInput (packingBudget q) :=
  fun N d r c hd hr hc => ⟨rankAt o h hq N d r c hd hr hc⟩

def withSigner (hq : Time.Poly q)
    (sign : ∀ (E D : Type) [Fintype E] [Fintype D], Discrepancy.Signer E D) :
    Solvers (packingBudget q) :=
  ⟨sign,rankAt o h hq⟩

end ThinTrees.FaceAlgorithm
