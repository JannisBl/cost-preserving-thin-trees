module

public import ThinTrees.ExecPanelTime
public import ThinTrees.ExecTriangleTime
public import ThinTrees.ExecSitesAddress
public import ThinTrees.ExecSigningLap

@[expose] public section

/-! # The input to one step of the auxiliary-form algorithm

Every response is computed from the current site hierarchy and a
rational panel. The graph Laplacian uses all trees in the current pack,
including copies that have no surviving site record. -/

namespace ThinTrees.Runtime.Attempt
open Turing.MultiTapeTM ComputableInPolyTime Marginal Refined
open ExecSites (Trial encTrial addresses original)
open Deletion.Metric (Table encTable)
open Series (Family encFamily)
open Centers (Query encQuery)

def dim (x : Trial) := vertices x.1 - 1
def count (x : Trial) := (addresses x.2.2.1).length
def rounds (x : Trial) := ticks (dim x) x.2.1 (count x)

def lap (x : Trial) := ExecSigning.lap (dim x) x.1.1 (ExecSigning.usage x.1.1 x.2.2.2)

def attach (x : Trial) (p : Family) : Query :=
  let records := ((original x).zip p.tail).map fun v => (v.1.1,v.1.2,v.2)
  ((((dim x,x.2.1,p.headD [],records),addresses x.2.2.1),x.2.2.1.map Prod.fst),lap x)

theorem dim_time : ComputableInPolyTime dim encTrial encUnary :=
  unary_sub' (vertices_time.comp (id' (encIn := encTrial)).fst') (const 1)

theorem count_time : ComputableInPolyTime count encTrial encUnary :=
  (ExecSites.addresses_time.comp (id' (encIn := encTrial)).snd'.snd'.fst').length_list'

theorem rounds_time : ComputableInPolyTime rounds encTrial encUnary :=
  Series.ticks_time dim_time (id' (encIn := encTrial)).snd'.fst' count_time

theorem lap_time : ComputableInPolyTime lap encTrial encTable := by
  have x := id' (encIn := encTrial)
  exact ExecSigning.lap_time dim_time x.fst'.fst'
    (ExecSigning.usage_time x.fst'.fst' x.snd'.snd'.snd')

theorem attach_time : ComputableInPolyTime (fun p => attach p.1 p.2)
    (encProd encTrial encFamily) encQuery := by
  have x := fst encTrial encFamily
  have y := snd encTrial encFamily
  have z := x.snd'.snd'.fst'
  have hp := (zip LeafLP.encPair encTable).comp
    ((ExecSites.original_time.comp x).prod ((ComputableInPolyTime.tail (encA := encTable)).comp y))
  have a := fst LeafLP.encPair encTable
  have hr := (a.fst'.prod (a.snd'.prod (snd _ _))).map.comp hp
  have hd := (dim_time.comp x).prod (x.snd'.fst'.prod (((headD [] (encA := encTable)).comp y).prod hr))
  have hs := (id' (encIn := ExecSites.encCell)).fst'.map.comp z
  exact ((hd.prod (ExecSites.addresses_time.comp z)).prod hs).prod (lap_time.comp x)

variable {n m t : ℕ} {G : Graph (n+1) m} {z : QVector m} {T : Pack G (real z) t}
  (A : Refined T) (v : Refined.Prices A) (hz : real z ∈ G.poly)

def input : Trial := (point G z,t,ExecSites.family A v,Face.trees T)

theorem count_eq : count (input A v) = Fintype.card A.pool.Edge := by
  have h := Series.length (ExecSites.order A.pool)
  simp only [Series.labels,List.length_cons,List.length_map] at h
  simp only [count,input,ExecSites.addresses_eq,List.length_map]
  exact Nat.succ.inj h

include hz in
theorem dim_eq : dim (input A v) = n := by
  rw [dim,input,vertices_point G z (order_bound hz)]
  rfl

include hz in
theorem rounds_eq : rounds (input A v) = Refined.rounds A.pool := by
  rw [rounds,dim_eq A v hz,count_eq]
  exact time_eq A.pool

include hz in
theorem attach_eq (R : Panel A.pool) :
    attach (input A v) (Series.pack (ExecSites.order A.pool) R) =
      Centers.query (ExecSites.order A.pool) R := by
  have hl : lap (input A v) = Deletion.Metric.table (lapQ T) := by
    rw [lap,dim_eq A v hz]
    change ExecSigning.lap n (graph G) (ExecSigning.usage (graph G) (Face.trees T)) = _
    rw [ExecSigning.usage_eq,ExecSigning.lap_eq]
    rfl
  rw [attach,dim_eq A v hz,hl]
  simp only [input,ExecSites.original_eq A v hz,Series.pack,Series.labels,List.map_cons,
    List.tail_cons,List.headD_cons,List.map_map,Function.comp_def,List.zip_map',
    ExecSites.addresses_eq]
  simp only [ExecSites.family,List.map_ofFn,Function.comp_def,ExecSites.cell]
  rfl

end ThinTrees.Runtime.Attempt
