module

public import ThinTrees.ExecSitesInitial

@[expose] public section

/-! # A polynomial storage guard for the restart loop

Sparsity bounds the number of local records. The price certificate
bounds the bit widths of both natural numbers in each rate. -/

namespace ThinTrees.Runtime.ExecSites
open Turing.MultiTapeTM ComputableInPolyTime
open Marginal Finset
open Deletion (encIds encPairs)
open Deletion.Orient (encQuotient)

def quotientBound (k : ℕ) := 2*k+1 + (k*k)*(2*(2*k+1+k)+1)
def rateBound (k : ℕ) := k+(k+1)*k+1
def cellBound (k : ℕ) :=
  2*(2*quotientBound k+1+bagBound k)+1 +
    (2*((k*k)*(2*k+1))+1 + (2*rateBound k+1+rateBound k))
def cap (k : ℕ) := k*(2*cellBound k+1)

def limit (p : Input) := cap ((encPoint p.1).length+1+p.2.length)

theorem cap_poly : Time.Poly cap := by
  unfold cap cellBound rateBound quotientBound bagBound
  repeat' first | exact Time.Poly.id | exact Time.Poly.const _ | apply Time.Poly.add |
    apply Time.Poly.mul

theorem limit_time : ComputableInPolyTime limit encInput encUnary := by
  have h := unary_succ.comp ((encoding_length encPoint).comp (fst encPoint Face.encTrees))
  exact cap_poly.unary.comp (unary_add' h (snd encPoint Face.encTrees).length_list')

variable {n m t k : ℕ} {G : Graph (n+1) m} {z : QVector m} {T : Pack G (real z) t}

lemma quotient_le (P : Site n m) (hr : P.rank + 1 ≤ k) (he : P.ne ≤ k*k) :
    (encQuotient (graph P.H)).length ≤ quotientBound k := by
  rw [encQuotient,graph,length_encProd,quotientBound]
  refine Nat.add_le_add (by simpa using hr) ?_
  refine length_encList_le_mul _ (List.length_ofFn.le.trans he) ?_
  intro p hp
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
  have hs := (P.H.src i).isLt.le.trans hr
  have hd := (P.H.dst i).isLt.le.trans hr
  simp only [LeafLP.encPair,length_encProd,encUnary_apply,List.length_replicate]
  omega

lemma labels_le (P : Site n m) (hm : m ≤ k) (he : P.ne ≤ k*k) :
    (encIds (List.ofFn (fun e => (P.label e).val))).length ≤ (k*k)*(2*k+1) := by
  refine length_encList_le_mul _ (List.length_ofFn.le.trans he) ?_
  intro p hp
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
  simpa using (P.label i).isLt.le.trans hm

lemma rate_le {a : ℕ} (ha : a ≤ 2^Site.DenseSearch.digits n t)
    (hn : n ≤ k) (ht : t ≤ k) : (encNat a).length ≤ rateBound k := by
  rw [encNat_apply,Nat.size_eq_bits_len]
  refine Nat.size_le.mpr (ha.trans_lt (Nat.pow_lt_pow_right (by decide) ?_))
  unfold rateBound Site.DenseSearch.digits
  apply Nat.lt_succ_of_le
  gcongr

lemma cell_le (A : Refined T) (v : Refined.Prices A) (i : Fin A.q)
    (hn : n+1 ≤ k) (hm : m ≤ k) (ht : t ≤ k) :
    (encCell (cell (A.site i) (v.atSite i))).length ≤ cellBound k := by
  have hn' := (Nat.le_succ n).trans hn
  have hr := (Nat.succ_le_succ (Refined.site_order (A := A) i)).trans hn
  have he := (Refined.site_edges (A := A) i).trans (Nat.mul_le_mul ht hn')
  have hq := quotient_le (A.site i) hr he
  rw [encQuotient,length_encProd] at hq
  have hl := labels_le (A.site i) hm he
  have hb : (Deletion.Visit.encBags (Deletion.Visit.bags (A.site i))).length ≤ bagBound k :=
    bags_le (A.site i).bags hn hr
  have hh := rate_le (v.size i).1 hn' ht
  have hu := rate_le (v.size i).2 hn' ht
  simp only [encCell,cell,rate,encRate,length_encProd,cellBound]
  omega

theorem family_le (A : Refined T) (v : Refined.Prices A) (hz : real z ∈ G.poly) :
    (encFamily (family A v)).length ≤ limit (point G z,Face.trees T) := by
  obtain ⟨hn,hm,_⟩ := TightSearch.parameters hz
  simp only [limit,Face.trees_length,cap]
  refine length_encList_le_mul _ (List.length_ofFn.le.trans (A.size.trans (by omega))) ?_
  intro c hc
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
  exact cell_le A v i (by omega) (by omega) (by omega)

end ThinTrees.Runtime.ExecSites
