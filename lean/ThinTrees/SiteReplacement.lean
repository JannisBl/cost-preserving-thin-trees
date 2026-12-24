module

public import ThinTrees.SiteExpansion

@[expose] public section

/-! # One deterministic restart step, Section 2.3

Charges include every directed cut, the queries and graphic tests for
both maximum forest unions, and the scans of masks, child indices and
edge labels. The rank and strength certificates are proof data.
-/

namespace ThinTrees.Refined
open Site.DenseSearch Finset PackingAlgorithm

variable {n m t K : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t} {A : Refined T}

structure Replacement (A : Refined T) where
  state : Refined T
  prices : Prices state
  count : state.q = A.q+1
  work : ℕ

/-- Trials for the two rounded powers, mask and rank scans for the two
vertex numberings and bags, both ordered label restrictions, and the
prefix sums enumerating the updated family. -/
def indexWork (t s d a h : ℕ) :=
  (t+1) + (s+1) + 2*(d*d + d*d*d) + 2*(a + a*(a+2)) + (h+1)*(h+1)

def splitQuota (n t K : ℕ) :=
  branchQuota (n+1) (t*n) t K + indexWork t (n+1) (n+1) (t*n) n

variable (v : Prices A) (D : CostLP.IntegerCut.Solver)
    (i : Fin A.q) (o : Optimizer (A.site i).ne t 1 K)
    {U W : Finset (Fin ((A.site i).rank+1))} (test : (A.site i).Test t (tau t) U W)
    (ht : 0 < t) (hlarge : 200 * (tau t:ℝ) ≤ t)

def Prices.split (v : Prices A) (D : CostLP.IntegerCut.Solver)
    (i : Fin A.q) (o : Optimizer (A.site i).ne t 1 K)
    {U W : Finset (Fin ((A.site i).rank+1))} (test : (A.site i).Test t (tau t) U W)
    (ht : 0 < t) (hlarge : 200 * (tau t:ℝ) ≤ t) : Replacement A :=
  let B := branch D o (v.atSite i) (A.ready i).compat (v.sound i) test ht hlarge
  let L := amendOne v i B
  ⟨A.indexedExpand L,A.indexedPrices L,indexed_count v i B,
    B.work + indexWork t U.card (n+1) (A.site i).ne A.q⟩

lemma site_order (i : Fin A.q) : (A.site i).rank ≤ n :=
  (single_le_sum (f := fun j => (A.site j).rank) (fun _ _ => Nat.zero_le _)
    (mem_univ i)).trans_eq A.rank

lemma site_edges (i : Fin A.q) : (A.site i).ne ≤ t*n := by
  have h := (A.ready i).sparse univ
  have hh : (A.site i).H.inside univ = univ := by ext; simp
  rw [hh,card_univ,card_univ,Fintype.card_fin,Fintype.card_fin,Nat.add_sub_cancel] at h
  exact h.trans (Nat.mul_le_mul_left _ (site_order i))

theorem Prices.split_cost : (v.split D i o test ht hlarge).work ≤ splitQuota n t K := by
  have hs := A.size
  have hd := site_order i
  have ha := site_edges i
  have hu : U.card ≤ n+1 := by
    have : U.card ≤ (A.site i).rank+1 := by simpa using card_le_univ U
    omega
  let B := branch D o (v.atSite i) (A.ready i).compat (v.sound i) test ht hlarge
  refine Nat.add_le_add (B.bound.trans ?_) ?_
  · unfold branchQuota perCall Partial.quota
    gcongr
  unfold indexWork
  gcongr

theorem splitQuota_poly {f : ℕ → ℕ} (hf : Time.Poly f) :
    Time.Poly (fun k => splitQuota k k (f k)) := by
  unfold splitQuota indexWork branchQuota perCall Partial.quota
  repeat' first | exact Time.Poly.id | exact Time.Poly.const _ | exact hf
                | apply Time.Poly.add | apply Time.Poly.mul

theorem splitQuota_mono {N T Q : ℕ} (hn : n ≤ N) (ht : t ≤ T) (hk : K ≤ Q) :
    splitQuota n t K ≤ splitQuota N T Q := by
  unfold splitQuota indexWork branchQuota perCall Partial.quota
  gcongr

end ThinTrees.Refined
