module

public import ThinTrees.ExecSigningWeights
public import ThinTrees.ExecSigningLDL

@[expose] public section

/-! # Explicit edge and coordinate order of the single signing call

Edges and local coordinates are ordered by site, then by local position.
Original coordinates precede the local blocks. The same edge enumeration
determines the pullback table for the positive mask. -/

namespace ThinTrees.ExecSigning
open ThinTrees.Runtime
open Runtime.LeafLP (Order)
open Marginal
open ExecTerminal (orderEquiv order_list order_rank)
open Turing.MultiTapeTM ComputableInPolyTime

abbrev Address := ℕ × ℕ
abbrev encAddress := encProd encUnary encUnary
abbrev SiteData := GraphData × List ℕ
abbrev encSite := encProd encGraphData (encList encNat)
abbrev Sites := List SiteData
abbrev encSites := encList encSite

def order {k : ℕ} (d : Fin k → ℕ) : Order ((i : Fin k) × Fin (d i)) where
  elems := (List.finRange k).flatMap fun i => List.ofFn (fun j => Sigma.mk i j)
  nodup := by
    rw [List.nodup_flatMap]
    constructor
    · exact fun i _ => List.nodup_ofFn_ofInjective (by intro j a h; simpa using h)
    apply (List.nodup_finRange k).pairwise_of_forall_ne
    intro i _ j _ hne
    simp [Function.onFun,List.disjoint_iff_ne,List.mem_ofFn,hne]
  all := by
    rintro ⟨i,j⟩
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_ofFn.mpr ⟨j,rfl⟩⟩

def addr {k : ℕ} {d : Fin k → ℕ} (a : (i : Fin k) × Fin (d i)) : Address :=
  (a.1.val,a.2.val)

lemma addr_injective {k : ℕ} {d : Fin k → ℕ} : Function.Injective (addr (d := d)) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  simp only [addr,Prod.mk.injEq,Fin.val_inj] at h
  obtain ⟨rfl,h⟩ := h
  exact congrArg (Sigma.mk i) (Fin.ext h)

def addresses (l : Sites) (d : SiteData → ℕ) : List Address :=
  (List.range l.length).flatMap fun i =>
    (List.range (d (l.getD i default))).map fun j => (i,j)

def rows (l : Sites) := addresses l (fun a => a.2.length)
def cols (l : Sites) := addresses l (fun a => dim a.1)

def reindex (l : Sites) (i : ℕ) : Repacking.Table :=
  let a := l.getD i default
  (a.1,a.2,(List.range a.2.length).map fun j => (rows l).idxOf (i,j))

variable {n m t b : ℕ} {G : Graph (n+1) m} {z : QVector m} {T : Pack G (real z) t}
  (Q : Bundle T b)

def sites : Sites :=
  List.ofFn fun i => (graph (Q.H i),List.ofFn fun e => (Q.label ⟨i,e⟩).val)

def coordinates : Order (Fin n ⊕ Q.Coord) := (Order.fin n).sum (order Q.nv)

lemma addresses_eq {k : ℕ} (v : Fin k → SiteData) (d : Fin k → ℕ) (D : SiteData → ℕ)
    (h : ∀ i, D (v i) = d i) :
    addresses (List.ofFn v) D = (order d).elems.map addr := by
  simp only [addresses,List.length_ofFn,order,List.map_flatMap,List.map_ofFn,Function.comp_def]
  rw [← Order.fin_map k,List.flatMap_map]
  simp only [Order.fin,lookup,h,tabulate_eq,addr]

lemma rows_eq : rows (sites Q) = (order Q.ne).elems.map addr :=
  addresses_eq _ _ _ (by intro i; exact List.length_ofFn)

lemma cols_eq (hb : 1 ≤ b) : cols (sites Q) = (order Q.nv).elems.map addr :=
  addresses_eq _ _ _ (fun i => dim_eq (G := Q.H i) (Q.vertex_le hb i))

noncomputable def table (i : Fin Q.q) : Repacking.Table :=
  (graph (Q.H i),List.ofFn fun e => (Q.label ⟨i,e⟩).val,
    List.ofFn fun e => ((orderEquiv (order Q.ne)).symm ⟨i,e⟩).val)

lemma reindex_eq (i : Fin Q.q) : reindex (sites Q) i.val = table Q i := by
  rw [reindex,rows_eq]
  simp only [sites,lookup,List.length_ofFn,tabulate_eq,table]
  exact congrArg (fun v => (graph (Q.H i),List.ofFn (fun e => (Q.label ⟨i,e⟩).val),v))
    (congrArg List.ofFn (funext fun j => order_rank (order Q.ne) addr_injective ⟨i,j⟩))

end ThinTrees.ExecSigning
