module

public import ThinTrees.ExecSitesOrder

@[expose] public section

/-! # Local indices and original endpoints in a common order -/

namespace ThinTrees.Runtime.ExecSites
open Turing.MultiTapeTM ComputableInPolyTime
open Deletion (encPairs)
open Marginal

def addresses (l : List Cell) :=
  (List.range l.length).flatMap fun i =>
    (List.range (l.getD i default).2.1.length).map fun j => (i,j)

def endpoint (x : Trial) (a : ℕ × ℕ) :=
  let i := ((x.2.2.1.getD a.1 default).2.1).getD a.2 0
  let e := x.1.1.2.getD i (0,0)
  (min (vertices x.1) e.1,min (vertices x.1) e.2)

def original (x : Trial) := (addresses x.2.2.1).map (endpoint x)

theorem addresses_time : ComputableInPolyTime addresses encFamily encPairs := by
  have h := id' (encIn := encFamily)
  have hl := fst encFamily encUnary
  have hi := snd encFamily encUnary
  have hc := listGetDWithInput hl hi default
  unfold addresses
  apply flatMapWithInput (range.comp h.length_list')
  exact mapWith id' hi (range.comp hc.snd'.fst'.length_list')

theorem endpoint_time : ComputableInPolyTime (fun p => endpoint p.1 p.2)
    (encProd encTrial LeafLP.encPair) LeafLP.encPair := by
  have h := fst encTrial LeafLP.encPair
  have a := snd encTrial LeafLP.encPair
  have hc := listGetDWithInput h.snd'.snd'.fst' a.fst' default
  have hi := listGetDWithInput hc.snd'.fst' a.snd' 0
  have he := listGetDWithInput h.fst'.fst'.snd' hi (0,0)
  have hn := vertices_time.comp h.fst'
  exact (binary_min_unary' hn he.fst').prod (binary_min_unary' hn he.snd')

theorem original_time : ComputableInPolyTime original encTrial encPairs :=
  mapWith endpoint_time id' (addresses_time.comp (id' (encIn := encTrial)).snd'.snd'.fst')

variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}

theorem addresses_eq (A : Refined T) (v : Refined.Prices A) :
    addresses (family A v) = (order A.pool).elems.map (address A.pool) := by
  simp only [addresses,family,List.flatMap_def,List.length_ofFn,tabulate_eq,lookup,
    cell,order,List.map_ofFn,Function.comp_def]
  exact ofFn_sigma A.pool.ne (address A.pool)

variable {z : QVector m} {T : Pack G (real z) t}

theorem endpoint_eq (A : Refined T) (v : Refined.Prices A) (hz : real z ∈ G.poly)
    (e : A.pool.Edge) :
    endpoint (point G z,t,family A v,Face.trees T) (address A.pool e) = ends A.pool e := by
  rcases e with ⟨i,j⟩
  let i' : Fin A.q := i
  let j' : Fin (A.site i').ne := j
  change endpoint (point G z,t,family A v,Face.trees T) (i'.val,j'.val) =
    ((G.src ((A.site i').label j')).val,(G.dst ((A.site i').label j')).val)
  simp only [endpoint,family,lookup,cell,vertices_point G z (order_bound hz)]
  simp only [point,graph,lookup]
  exact Prod.ext (min_eq_right (G.src _).isLt.le) (min_eq_right (G.dst _).isLt.le)

theorem original_eq (A : Refined T) (v : Refined.Prices A) (hz : real z ∈ G.poly) :
    original (point G z,t,family A v,Face.trees T) = (order A.pool).elems.map (ends A.pool) := by
  simp only [original,addresses_eq,List.map_map,Function.comp_def,endpoint_eq A v hz]

end ThinTrees.Runtime.ExecSites
