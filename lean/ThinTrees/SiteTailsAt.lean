module

public import ThinTrees.SiteReplacement
public import ThinTrees.SiteOrient

@[expose] public section

/-! # Computing the tails in a refined quotient, Sections 2.3–2.4

Sparsity implies that the maximum union has full cardinality. Use the
first assigned forest of each record, and orient its links by the two
bounded component searches. The input to the integer rank minimizer
has exactly the original number of records of the quotient.
-/

namespace ThinTrees.Site
open Finset UnionRank PackingAlgorithm

variable {n m t K : ℕ} {P : Site n m}

theorem Sparse.all_forests (hs : P.Sparse t) (hg : P.H.trees.Nonempty) :
    UnionOf P.H.trees t univ := by
  obtain ⟨F⟩ := hs.forests
  refine ⟨F.links,fun i => ?_,fun e => ?_⟩
  · apply (forest_oracle hg _).mp
    apply CostLP.acyclic_iff.mpr
    intro d hd
    obtain ⟨s,hc,hu⟩ := F.cut d
    exact ⟨s,hc,fun f hf => hu f ((mem_filter.mp hf).2.trans (mem_filter.mp hd).2.symm)⟩
  simp [mark,Forests.links]

theorem colors_exist (o : Optimizer P.ne t 1 K) (ht : 0 < t)
    (hg : P.H.trees.Nonempty) (hs : P.Sparse t) (e : Fin P.ne) :
    (univ.filter fun i => e ∈ (Partial.pack o P.H t (mark univ)).1 i).Nonempty := by
  obtain ⟨ha,_,_,_,hmax⟩ := Partial.maximum o hg le_rfl ht univ
  have he := eq_of_subset_of_card_le ha (hmax univ (Subset.refl _) (hs.all_forests hg))
  have hm : e ∈ (Partial.keep o P.H t univ).1 := he.symm ▸ mem_univ e
  obtain ⟨i,hi,h⟩ := mem_biUnion.mp hm
  exact ⟨i,mem_filter.mpr ⟨hi,h⟩⟩

def partition (o : Optimizer P.ne t 1 K) (ht : 0 < t)
    (hg : P.H.trees.Nonempty) (hs : P.Sparse t) : Forests P t := by
  let V := (Partial.pack o P.H t (mark univ)).1
  let color := fun e => (univ.filter fun i => e ∈ V i).min' (colors_exist o ht hg hs e)
  have hc (e) : e ∈ V (color e) := (mem_filter.mp (min'_mem _ (colors_exist o ht hg hs e))).2
  refine ⟨color,fun e => ?_⟩
  have hu (e : Fin P.ne) : mark univ e ≤ 1 := by simp [mark]
  have hm : ∑ e : Fin P.ne, mark univ e ≤ P.ne := by simp [mark]
  obtain ⟨T,hT,hsub⟩ := (Partial.pack_spec o hg le_rfl ht hu hm).1 (color e)
  obtain ⟨s,hcross,hcut⟩ := hT.2 e (hsub (hc e))
  exact ⟨s,hcross,fun d hd h => hcut _ (hsub (hd ▸ hc d)) h⟩

end ThinTrees.Site

namespace ThinTrees.Refined
open Finset PackingAlgorithm

variable {n m t K : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}

theorem site_connected (A : Refined T) (i : Fin A.q) (ht : 0 < t)
    (hlarge : 200 * (tau t:ℝ) ≤ t) : (A.site i).H.trees.Nonempty := by
  have hs : (A.site i).H.StrongOn univ (Site.reserve t (A.site i).rank) := by
    intro k p h
    rw [inter_univ]
    exact (A.ready i).strength k p h
  exact hs.trees_nonempty (by
    linarith [Site.reserve_lower (t := t) (A.site i).pos,show (0:ℝ) < t by positivity])

def tailsAt (A : Refined T) (i : Fin A.q) (o : Optimizer (A.site i).ne t 1 K)
    (ht : 0 < t) (hlarge : 200 * (tau t:ℝ) ≤ t) : Site.Tails (A.site i) t :=
  (Site.partition o ht (A.site_connected i ht hlarge) (A.ready i).sparse).rooted

/-- The two reachability searches each take d rounds with two scans per
round. We charge full label scans to enumerate the forest and to remove
the distinguished record, and a vertex scan to select the root. -/
def tailScans (d a t : ℕ) := a * (t + 2*a + 2*(d*(2*a)) + d + 1)

def tailQuota (n t K : ℕ) :=
  Partial.quota (t*n) t K + tailScans (n+1) (t*n) t

def tailWork (A : Refined T) (i : Fin A.q) (o : Optimizer (A.site i).ne t 1 K) :=
  (Partial.pack o (A.site i).H t (mark univ)).2 +
    tailScans ((A.site i).rank+1) (A.site i).ne t

theorem tailWork_le (A : Refined T) (i : Fin A.q) (o : Optimizer (A.site i).ne t 1 K)
    (ht : 0 < t) (hlarge : 200 * (tau t:ℝ) ≤ t) :
    A.tailWork i o ≤ tailQuota n t K := by
  have hg := A.site_connected i ht hlarge
  have hu (e : Fin (A.site i).ne) : mark univ e ≤ 1 := by simp [mark]
  have hm : ∑ e : Fin (A.site i).ne, mark univ e ≤ (A.site i).ne := by simp [mark]
  have h := (Partial.pack_spec o hg le_rfl ht hu hm).2.2.2
  have ha := site_edges i
  have hd := site_order i
  refine Nat.add_le_add (h.trans ?_) ?_
  · unfold Partial.quota
    gcongr
  unfold tailScans
  gcongr

theorem tailQuota_poly {f : ℕ → ℕ} (hf : Time.Poly f) :
    Time.Poly (fun k => tailQuota k k (f k)) := by
  unfold tailQuota tailScans Partial.quota
  repeat' first | exact Time.Poly.id | exact Time.Poly.const _ | exact hf
                | apply Time.Poly.add | apply Time.Poly.mul

theorem tailQuota_mono {N T Q : ℕ} (hn : n ≤ N) (ht : t ≤ T) (hk : K ≤ Q) :
    tailQuota n t K ≤ tailQuota N T Q := by
  unfold tailQuota tailScans Partial.quota
  gcongr

end ThinTrees.Refined
