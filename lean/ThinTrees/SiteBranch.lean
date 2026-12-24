module

public import ThinTrees.SitePrune
public import ThinTrees.SiteSplit
public import ThinTrees.SiteDenseChoice

@[expose] public section

/-! # Both children of a refinement, with integer rates

Use the actual mask returned by the exclusion search. Number its vertices
and the contracted vertices in increasing order. Both children retain
a maximum union of forests, with each edge carrying its original label.
-/

namespace ThinTrees.Site.DenseSearch
open CostLP Decomposition Finset PackingAlgorithm

variable {n m t K : ℕ} {G : Graph (n+1) m} {P : Site n m} {p : Price}
    {U W : Finset (Fin (P.rank+1))}

def branchQuota (d a t K : ℕ) :=
  d^3 + (d^3 * perCall d a + d*d) + 2 * Partial.quota a t K

structure Fork (G : Graph (n+1) m) (P : Site n m) (t K : ℕ) where
  left : Site n m
  right : Site n m
  inner : Price
  outer : Price
  work : ℕ
  split : P.Split left right
  lr : Ready G t left
  rr : Ready G t right
  ls : ∃ q, Tracks inner n t left.rank q ∧ left.Strength q
  rs : ∃ q, Tracks outer n t right.rank q ∧ right.Strength q
  bound : work ≤ branchQuota (P.rank+1) P.ne t K

theorem rate_pos {r : ℕ} {q : ℝ} (ht : 0 < t) (hr : 0 < r)
    (hlarge : 200 * (tau t:ℝ) ≤ t) (h : Tracks p n t r q) :
    0 < q := by
  have hbound := (reserve_lower (t := t) hr).trans h.rate.lower
  linarith [show (0:ℝ) < t by positivity]

theorem exact_rate (h : ∃ q, Tracks p n t P.rank q ∧ P.Strength q) :
    Tracks p n t P.rank ((p.num:ℝ)/p.den) ∧ P.Strength ((p.num:ℝ)/p.den) := by
  obtain ⟨q,hr,hs⟩ := h
  rw [← hr.eq,mul_comm,mul_div_cancel_right₀ q (by exact_mod_cast hr.pos.ne')]
  exact ⟨hr,hs⟩

set_option maxHeartbeats 800000 in
def branch (D : IntegerCut.Solver) (o : Optimizer P.ne t 1 K) (p : Price)
    (hc : P.Compatible G) (hr : ∃ q, Tracks p n t P.rank q ∧ P.Strength q)
    (ht : P.Test t (tau t) U W) (htp : 0 < t) (hlarge : 200 * (tau t:ℝ) ≤ t) :
    Fork G P t K := by
  let z := chooseInner D P p t U W
  let Y := z.2.1
  have h := ht.choose_integer D (exact_rate hr).1 (exact_rate hr).2 htp hlarge
  have hy : 2 ≤ Y.card := h.1.two
  have hp : Y.card ≤ P.rank := h.1.proper
  have hy' : 2 ≤ Yᶜ.card + 1 := by rw [card_compl,Fintype.card_fin]; omega
  let J := numbering Y (card_pos.mp (by omega))
  have hi := h.2.1
  have ho : Tracks p n t (Yᶜ.card+1-1) ((p.num:ℝ)/p.den) := by
    rw [show Yᶜ.card + 1 - 1 = P.rank - (Y.card - 1) by
      rw [card_compl,Fintype.card_fin]; omega]
    exact h.2.2.1
  have heq : z.1.level = (p.num:ℝ)/p.den - splitLoss (tau t) U.card := hi.level
  have hi' : Tracks z.1 n t (Y.card-1) z.1.level := by rw [heq]; exact hi
  let L := select o z.1 (G := G) (P.bags.left J) (quotient P.H J.left)
    P.label (P.H.inside Y) hy
    (fun e he ↦ ⟨P.bags.left_mem J (Graph.mem_inside.mp he).1 (hc e).1,
      P.bags.left_mem J (Graph.mem_inside.mp he).2 (hc e).2⟩)
    (fun e he heq ↦ P.proper e (J.left_inj (Graph.mem_inside.mp he).1
      (Graph.mem_inside.mp he).2 heq)) (by rw [heq]; exact left_strong J h.1.density h.1.minimal)
      hi' (rate_pos htp (show 0 < Y.card-1 by omega) hlarge hi')
  let R := select o p (G := G) (P.bags.right J) (quotient P.H J.right)
    P.label (P.H.inside Y)ᶜ hy'
    (fun e _ ↦ ⟨P.bags.right_mem J (hc e).1,P.bags.right_mem J (hc e).2⟩)
    (right_proper J) (right_strong J (exact_rate hr).2)
    ho (rate_pos htp (by omega) hlarge ho)
  let cost := (z.2.2.map fun B => B.result.length).sum + scans z.2.2 + (L.calls + R.calls)
  refine ⟨L.site,R.site,z.1,p,cost,
    realizes_split treePacking hy J L.realizes R.realizes,?_,?_,?_,?_,?_⟩
  · have hl : L.site.rank = Y.card-1 := by have := L.realizes.1; omega
    have hi' : Tracks z.1 n t L.site.rank z.1.level := hl.symm ▸ hi'
    exact ⟨L.compat,L.sparse,L.strength.mono hi'.rate.lower,_,hi'.rate,L.strength⟩
  · have he : R.site.rank = Yᶜ.card+1-1 := by have := R.realizes.1; omega
    have ho' : Tracks p n t R.site.rank ((p.num:ℝ)/p.den) := he.symm ▸ ho
    exact ⟨R.compat,R.sparse,R.strength.mono ho'.rate.lower,_,ho'.rate,R.strength⟩
  · refine ⟨_,?_,L.strength⟩
    rw [show L.site.rank = Y.card-1 by have := L.realizes.1; omega]
    exact hi'
  · refine ⟨_,?_,R.strength⟩
    rw [show R.site.rank = Yᶜ.card+1-1 by have := R.realizes.1; omega]
    exact ho
  unfold branchQuota cost
  rw [two_mul]
  exact Nat.add_le_add (Nat.add_le_add h.2.2.2.calls.le h.2.2.2.work.le)
    (Nat.add_le_add L.limit R.limit)

end ThinTrees.Site.DenseSearch
