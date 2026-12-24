module

public import ThinTrees.ExecSitesAddress

@[expose] public section

/-! # Retention masks and common pruning size -/

namespace ThinTrees.Runtime.ExecSites
open Turing.MultiTapeTM ComputableInPolyTime Finset
open Marginal Refined DenseLP.Binary

def keep (l : List Cell) (a : List ℚ) (i : ℕ) :=
  (List.range (l.getD i default).2.1.length).map fun j =>
    decide (a.getD ((addresses l).idxOf (i,j)) 0 ≤ 1/2)

def floor (t : ℕ) (c : Cell) := min t (c.2.2.1 / c.2.2.2)

def lowest (t : ℕ) (l : List Cell) :=
  let f := l.map (floor t)
  (f.filter fun i => f.all (fun j => decide (i ≤ j))).headD 0

def count (t : ℕ) (l : List Cell) := lowest t l - 2 * up t 1 4

section Time
variable {X : Type} {enc : X ↪ List Bool} {l : X → List Cell}
  {a : X → List ℚ} {i t : X → ℕ}

theorem keep_time (hl : ComputableInPolyTime l enc encFamily)
    (ha : ComputableInPolyTime a enc encVec) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => keep (l x) (a x) (i x)) enc encBits := by
  have h := fst enc encUnary
  have hj := snd enc encUnary
  have hn := (listGetDWithInput hl hi default).snd'.fst'.length_list'
  have hk := idxOfWithInput (addresses_time.comp (hl.comp h)) ((hi.comp h).prod hj)
  apply mapToBitsWithInput (range.comp hn)
  exact rat_le' (listGetDWithInput (ha.comp h) hk 0) (const (1/2))

theorem floor_time : ComputableInPolyTime (fun p => floor p.1 p.2)
    (encProd encUnary encCell) encUnary := by
  have h := (snd encUnary encCell).snd'.snd'
  exact binary_min_unary' (fst _ _) (binary_div' h.fst' h.snd')

theorem lowest_time (ht : ComputableInPolyTime t enc encUnary)
    (hl : ComputableInPolyTime l enc encFamily) :
    ComputableInPolyTime (fun x => lowest (t x) (l x)) enc encUnary := by
  have hf := mapWith floor_time ht hl
  have hu := unary_le' (fst encUnary encUnary) (snd _ _)
  have ha := allWith hu (snd enc encUnary) (hf.comp (fst enc encUnary))
  exact (headD 0 (encA := encUnary)).comp (filterWithInput
    (test := fun x i => ((l x).map (floor (t x))).all fun j => decide (i ≤ j)) hf ha)

theorem count_time (ht : ComputableInPolyTime t enc encUnary)
    (hl : ComputableInPolyTime l enc encFamily) :
    ComputableInPolyTime (fun x => count (t x) (l x)) enc encUnary :=
  unary_sub' (lowest_time ht hl) (unary_mul' (const 2) ((Deletion.up_time 1 4).comp ht))

end Time

variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  (A : Refined T) (v : Prices A)

theorem lookup_penalty (H : History A.pool) (e : A.pool.Edge) :
    let a := (order A.pool).elems.map (penalty H)
    a.getD ((addresses (family A v)).idxOf (address A.pool e)) 0 = penalty H e := by
  let L := order A.pool
  have hinj : Function.Injective (address A.pool) := by
    rintro ⟨i,j⟩ ⟨k,u⟩ hh
    simp only [address,Prod.mk.injEq,Fin.val_inj] at hh
    obtain ⟨rfl,he⟩ := hh
    exact congrArg (Sigma.mk i) (Fin.ext he)
  have hd := L.nodup.map hinj
  obtain ⟨i,hi,he⟩ := List.getElem_of_mem (L.all e)
  let y := L.elems.map (address A.pool)
  have hy : i < y.length := by simpa [y] using hi
  have h : y[i] = address A.pool e := by simp [y,he]
  rw [addresses_eq]
  change (L.elems.map (penalty H)).getD (y.idxOf (address A.pool e)) 0 = _
  rw [← h,hd.idxOf_getElem,List.getD_eq_getElem _ _ (by simpa using hi),List.getElem_map,he]

theorem keep_eq (H : History A.pool) (i : Fin A.q) :
    keep (family A v) ((order A.pool).elems.map (penalty H)) i.val =
      maskOf (A.pool.selected (retained H) i) := by
  have hl : ((family A v).getD i.val default).2.1.length = A.pool.ne i := by
    simp only [family,lookup,cell,List.length_ofFn]
    rfl
  rw [keep,hl,tabulate_eq,maskOf]
  apply congrArg List.ofFn
  funext e
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  have he := lookup_penalty A v H ⟨i,e⟩
  simp only [address] at he
  rw [he]
  simp [Pool.selected,retained,penalty]

theorem floor_eq (ht : 0 < t) (i : Fin A.q) :
    floor t (cell (A.site i) (v.atSite i)) = v.floor i :=
  min_eq_right (v.floor_spec ht i).2.1

theorem lowest_eq (hn : 0 < n) (ht : 0 < t) : lowest t (family A v) = v.lowest hn := by
  simp only [lowest,family,List.map_ofFn,Function.comp_def,floor_eq A v ht]
  let f := List.ofFn v.floor
  let p := fun i => f.all (fun j => decide (i ≤ j))
  have h : v.lowest hn ∈ f.filter p := by
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' (Prices.inhabited A hn) v.floor
    refine List.mem_filter.mpr ⟨List.mem_ofFn.mpr ⟨i,hi.symm⟩,?_⟩
    apply List.all_eq_true.mpr
    intro j hj
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hj
    exact decide_eq_true (inf'_le _ (mem_univ k))
  change (f.filter p).headD 0 = _
  cases he : f.filter p with
  | nil => rw [he] at h; contradiction
  | cons b l =>
    obtain ⟨hb,hu⟩ := List.mem_filter.mp (show b ∈ f.filter p by rw [he]; simp)
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hb
    exact le_antisymm (of_decide_eq_true (List.all_eq_true.mp hu _ (List.mem_filter.mp h).1))
      (inf'_le _ (mem_univ j))

theorem count_eq (hn : 0 < n) (ht : 0 < t) : count t (family A v) = v.count hn := by
  rw [count,lowest_eq A v hn ht]
  rfl

end ThinTrees.Runtime.ExecSites
