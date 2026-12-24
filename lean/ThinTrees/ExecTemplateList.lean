module

public import ThinTrees.ExecTemplateValue

@[expose] public section

/-! # Ordered traversal of the threshold rows

The Cartesian scans use at most four indices and include all metric,
geometric, kernel, score and objective inequalities. -/

namespace ThinTrees.ExecTemplate
open ThinTrees.Runtime Runtime.Halving RuntimeThreshold Marginal
open Midpoint Midpoint.Program RuntimeEntropy.ChartOrder
open RuntimeEllipsoid (vector)

def enum {A : Type} [Fintype A] (a : Index A) := List.ofFn a.symm

lemma mem_enum {A : Type} [Fintype A] (a : Index A) (i : A) : i ∈ enum a :=
  List.mem_ofFn.mpr ⟨a i,a.symm_apply_apply i⟩

variable {m : ℕ} {O : Label m} {G D : Type} [Fintype G] [Fintype D]
    {R : Program (Vid O) ↥O G D} {x : Form} {e : Index ↥O} {g : Index G} {d : Index D}

def entriesNn (x : Form) : List Template :=
  ((List.range (width x)).flatMap fun i => (List.range (width x)).flatMap fun j => [makeNn x i j])

def orderNn (e : Index ↥O) (_g : Index G) (_d : Index D) : List (Threshold.Row ↥O G D) :=
  (enum (vertex e)).flatMap fun i => (enum (vertex e)).flatMap fun j => [.nn i j]

def entriesTri (x : Form) : List Template :=
  ((List.range (width x)).flatMap fun i => (List.range (width x)).flatMap fun j => (List.range (width x)).flatMap fun k => [makeTri x i j k])

def orderTri (e : Index ↥O) (_g : Index G) (_d : Index D) : List (Threshold.Row ↥O G D) :=
  (enum (vertex e)).flatMap fun i => (enum (vertex e)).flatMap fun j => (enum (vertex e)).flatMap fun k => [.tri i j k]

def entriesDiameter (x : Form) : List Template :=
  ((List.range (width x)).flatMap fun i => (List.range (width x)).flatMap fun j => [makeDiameter x i j])

def orderDiameter (e : Index ↥O) (_g : Index G) (_d : Index D) : List (Threshold.Row ↥O G D) :=
  (enum (vertex e)).flatMap fun i => (enum (vertex e)).flatMap fun j => [.diameter i j]

def entriesLower (x : Form) : List Template :=
  ((List.range (count x)).flatMap fun w => [makeLower x w])

def orderLower (e : Index ↥O) (_g : Index G) (_d : Index D) : List (Threshold.Row ↥O G D) :=
  (enum (e)).flatMap fun w => [.lower w]

def entriesPrize (x : Form) : List Template :=
  ((List.range (count x)).flatMap fun w => [makePrize x w])

def orderPrize (e : Index ↥O) (_g : Index G) (_d : Index D) : List (Threshold.Row ↥O G D) :=
  (enum (e)).flatMap fun w => [.prize w]

def entriesEdge (x : Form) : List Template :=
  ((List.range (count x)).flatMap fun w => [makeEdge x w])

def orderEdge (e : Index ↥O) (_g : Index G) (_d : Index D) : List (Threshold.Row ↥O G D) :=
  (enum (e)).flatMap fun w => [.edge w]

def entriesSubN (x : Form) : List Template :=
  ((List.range (grids x)).flatMap fun a => (List.range (width x)).flatMap fun i => (List.range (width x)).flatMap fun j => [makeSubN x a i j])

def orderSubN (e : Index ↥O) (g : Index G) (_d : Index D) : List (Threshold.Row ↥O G D) :=
  (enum (g)).flatMap fun a => (enum (vertex e)).flatMap fun i => (enum (vertex e)).flatMap fun j => [.subN a i j]

def entriesSubT (x : Form) : List Template :=
  ((List.range (grids x)).flatMap fun a => (List.range (width x)).flatMap fun i => (List.range (width x)).flatMap fun j => (List.range (width x)).flatMap fun k => [makeSubT x a i j k])

def orderSubT (e : Index ↥O) (g : Index G) (_d : Index D) : List (Threshold.Row ↥O G D) :=
  (enum (g)).flatMap fun a => (enum (vertex e)).flatMap fun i => (enum (vertex e)).flatMap fun j => (enum (vertex e)).flatMap fun k => [.subT a i j k]

def entriesResN (x : Form) : List Template :=
  ((List.range (grids x)).flatMap fun a => (List.range (width x)).flatMap fun i => (List.range (width x)).flatMap fun j => [makeResN x a i j])

def orderResN (e : Index ↥O) (g : Index G) (_d : Index D) : List (Threshold.Row ↥O G D) :=
  (enum (g)).flatMap fun a => (enum (vertex e)).flatMap fun i => (enum (vertex e)).flatMap fun j => [.resN a i j]

def entriesResT (x : Form) : List Template :=
  ((List.range (grids x)).flatMap fun a => (List.range (width x)).flatMap fun i => (List.range (width x)).flatMap fun j => (List.range (width x)).flatMap fun k => [makeResT x a i j k])

def orderResT (e : Index ↥O) (g : Index G) (_d : Index D) : List (Threshold.Row ↥O G D) :=
  (enum (g)).flatMap fun a => (enum (vertex e)).flatMap fun i => (enum (vertex e)).flatMap fun j => (enum (vertex e)).flatMap fun k => [.resT a i j k]

def entriesULo (x : Form) : List Template :=
  ((List.range (grids x)).flatMap fun a => [makeULo x a])

def orderULo (_e : Index ↥O) (g : Index G) (_d : Index D) : List (Threshold.Row ↥O G D) :=
  (enum (g)).flatMap fun a => [.uLo a]

def entriesUHi (x : Form) : List Template :=
  ((List.range (grids x)).flatMap fun a => [makeUHi x a])

def orderUHi (_e : Index ↥O) (g : Index G) (_d : Index D) : List (Threshold.Row ↥O G D) :=
  (enum (g)).flatMap fun a => [.uHi a]

def entriesCLo (x : Form) : List Template :=
  ((List.range (grids x)).flatMap fun a => [makeCLo x a])

def orderCLo (_e : Index ↥O) (g : Index G) (_d : Index D) : List (Threshold.Row ↥O G D) :=
  (enum (g)).flatMap fun a => [.cLo a]

def entriesCHi (x : Form) : List Template :=
  ((List.range (grids x)).flatMap fun a => [makeCHi x a])

def orderCHi (_e : Index ↥O) (g : Index G) (_d : Index D) : List (Threshold.Row ↥O G D) :=
  (enum (g)).flatMap fun a => [.cHi a]

def entriesQc (x : Form) : List Template :=
  ((List.range (grids x)).flatMap fun a => [makeQc x a])

def orderQc (_e : Index ↥O) (g : Index G) (_d : Index D) : List (Threshold.Row ↥O G D) :=
  (enum (g)).flatMap fun a => [.qc a]

def entriesPsi (x : Form) : List Template :=
  ((List.range (grids x)).flatMap fun a => [makePsi x a])

def orderPsi (_e : Index ↥O) (g : Index G) (_d : Index D) : List (Threshold.Row ↥O G D) :=
  (enum (g)).flatMap fun a => [.psi a]

def entriesOwn (x : Form) : List Template :=
  ((List.range (grids x)).flatMap fun a => [makeOwn x a])

def orderOwn (_e : Index ↥O) (g : Index G) (_d : Index D) : List (Threshold.Row ↥O G D) :=
  (enum (g)).flatMap fun a => [.own a]

def entriesBessel (x : Form) : List Template :=
  ((List.range (grids x)).flatMap fun a => [makeBessel x a])

def orderBessel (_e : Index ↥O) (g : Index G) (_d : Index D) : List (Threshold.Row ↥O G D) :=
  (enum (g)).flatMap fun a => [.bessel a]

def entriesTangent (x : Form) : List Template :=
  ((List.range (grids x)).flatMap fun a => (List.range (grids x)).flatMap fun b => (List.range (count x)).flatMap fun w => [makeTangent x a b w])

def orderTangent (e : Index ↥O) (g : Index G) (_d : Index D) : List (Threshold.Row ↥O G D) :=
  (enum (g)).flatMap fun a => (enum (g)).flatMap fun b => (enum (e)).flatMap fun w => [.tangent a b w]

def entriesPsd (x : Form) : List Template :=
  ((List.range (bins x)).flatMap fun l => [makePsd x l])

def orderPsd (_e : Index ↥O) (_g : Index G) (d : Index D) : List (Threshold.Row ↥O G D) :=
  (enum (d)).flatMap fun l => [.psd l]

def entriesKernel (x : Form) : List Template :=
  ((List.range (bins x)).flatMap fun l => (List.range (width x)).flatMap fun i => (List.range (width x)).flatMap fun j => [makeKernel x l i j])

def orderKernel (e : Index ↥O) (_g : Index G) (d : Index D) : List (Threshold.Row ↥O G D) :=
  (enum (d)).flatMap fun l => (enum (vertex e)).flatMap fun i => (enum (vertex e)).flatMap fun j => [.kernel l i j]

def entriesScore (x : Form) : List Template :=
  ((List.range (bins x)).flatMap fun l => (List.range (count x)).flatMap fun w => [makeScore x l w])

def orderScore (e : Index ↥O) (_g : Index G) (d : Index D) : List (Threshold.Row ↥O G D) :=
  (enum (d)).flatMap fun l => (enum (e)).flatMap fun w => [.score l w]

def entriesTarget (x : Form) : List Template :=
  ([makeTarget x])

def orderTarget (_e : Index ↥O) (_g : Index G) (_d : Index D) : List (Threshold.Row ↥O G D) :=
  [.target]

def set0 (x : Form) : List Template :=
  entriesNn x ++ entriesTri x ++ entriesDiameter x ++ entriesLower x ++ entriesPrize x ++ entriesEdge x

def part0 (e : Index ↥O) (g : Index G) (d : Index D) : List (Threshold.Row ↥O G D) :=
  orderNn e g d ++ orderTri e g d ++ orderDiameter e g d ++ orderLower e g d ++ orderPrize e g d ++ orderEdge e g d

def set1 (x : Form) : List Template :=
  entriesSubN x ++ entriesSubT x ++ entriesResN x ++ entriesResT x

def part1 (e : Index ↥O) (g : Index G) (d : Index D) : List (Threshold.Row ↥O G D) :=
  orderSubN e g d ++ orderSubT e g d ++ orderResN e g d ++ orderResT e g d

def set2 (x : Form) : List Template :=
  entriesULo x ++ entriesUHi x ++ entriesCLo x ++ entriesCHi x ++ entriesQc x ++ entriesPsi x

def part2 (e : Index ↥O) (g : Index G) (d : Index D) : List (Threshold.Row ↥O G D) :=
  orderULo e g d ++ orderUHi e g d ++ orderCLo e g d ++ orderCHi e g d ++ orderQc e g d ++ orderPsi e g d

def set3 (x : Form) : List Template :=
  entriesOwn x ++ entriesBessel x ++ entriesTangent x

def part3 (e : Index ↥O) (g : Index G) (d : Index D) : List (Threshold.Row ↥O G D) :=
  orderOwn e g d ++ orderBessel e g d ++ orderTangent e g d

def set4 (x : Form) : List Template :=
  entriesPsd x ++ entriesKernel x ++ entriesScore x ++ entriesTarget x

def part4 (e : Index ↥O) (g : Index G) (d : Index D) : List (Threshold.Row ↥O G D) :=
  orderPsd e g d ++ orderKernel e g d ++ orderScore e g d ++ orderTarget e g d

def templates (x : Form) := set0 x ++ set1 x ++ set2 x ++ set3 x ++ set4 x

def build (x : Form) : Description := (ids x,templates x)

def order (e : Index ↥O) (g : Index G) (d : Index D) :=
  part0 e g d ++ part1 e g d ++ part2 e g d ++ part3 e g d ++ part4 e g d

set_option maxHeartbeats 1000000 in
theorem covered (e : Index ↥O) (g : Index G) (d : Index D) (r : Threshold.Row ↥O G D) :
    r ∈ order e g d := by
  simp only [order,List.mem_append]
  cases r with
  | nn i j =>
    iterate 4 apply Or.inl
    simp only [part0,List.mem_append]
    iterate 5 apply Or.inl
    unfold orderNn
    exact List.mem_flatMap.mpr ⟨i,mem_enum _ _,List.mem_flatMap.mpr ⟨j,mem_enum _ _,List.mem_singleton.mpr rfl⟩⟩
  | tri i j k =>
    iterate 4 apply Or.inl
    simp only [part0,List.mem_append]
    iterate 4 apply Or.inl
    apply Or.inr
    unfold orderTri
    exact List.mem_flatMap.mpr ⟨i,mem_enum _ _,List.mem_flatMap.mpr ⟨j,mem_enum _ _,List.mem_flatMap.mpr ⟨k,mem_enum _ _,List.mem_singleton.mpr rfl⟩⟩⟩
  | diameter i j =>
    iterate 4 apply Or.inl
    simp only [part0,List.mem_append]
    iterate 3 apply Or.inl
    apply Or.inr
    unfold orderDiameter
    exact List.mem_flatMap.mpr ⟨i,mem_enum _ _,List.mem_flatMap.mpr ⟨j,mem_enum _ _,List.mem_singleton.mpr rfl⟩⟩
  | lower w =>
    iterate 4 apply Or.inl
    simp only [part0,List.mem_append]
    iterate 2 apply Or.inl
    apply Or.inr
    unfold orderLower
    exact List.mem_flatMap.mpr ⟨w,mem_enum _ _,List.mem_singleton.mpr rfl⟩
  | prize w =>
    iterate 4 apply Or.inl
    simp only [part0,List.mem_append]
    iterate 1 apply Or.inl
    apply Or.inr
    unfold orderPrize
    exact List.mem_flatMap.mpr ⟨w,mem_enum _ _,List.mem_singleton.mpr rfl⟩
  | edge w =>
    iterate 4 apply Or.inl
    simp only [part0,List.mem_append]
    apply Or.inr
    unfold orderEdge
    exact List.mem_flatMap.mpr ⟨w,mem_enum _ _,List.mem_singleton.mpr rfl⟩
  | subN a i j =>
    iterate 3 apply Or.inl
    apply Or.inr
    simp only [part1,List.mem_append]
    iterate 3 apply Or.inl
    unfold orderSubN
    exact List.mem_flatMap.mpr ⟨a,mem_enum _ _,List.mem_flatMap.mpr ⟨i,mem_enum _ _,List.mem_flatMap.mpr ⟨j,mem_enum _ _,List.mem_singleton.mpr rfl⟩⟩⟩
  | subT a i j k =>
    iterate 3 apply Or.inl
    apply Or.inr
    simp only [part1,List.mem_append]
    iterate 2 apply Or.inl
    apply Or.inr
    unfold orderSubT
    exact List.mem_flatMap.mpr ⟨a,mem_enum _ _,List.mem_flatMap.mpr ⟨i,mem_enum _ _,List.mem_flatMap.mpr ⟨j,mem_enum _ _,List.mem_flatMap.mpr ⟨k,mem_enum _ _,List.mem_singleton.mpr rfl⟩⟩⟩⟩
  | resN a i j =>
    iterate 3 apply Or.inl
    apply Or.inr
    simp only [part1,List.mem_append]
    iterate 1 apply Or.inl
    apply Or.inr
    unfold orderResN
    exact List.mem_flatMap.mpr ⟨a,mem_enum _ _,List.mem_flatMap.mpr ⟨i,mem_enum _ _,List.mem_flatMap.mpr ⟨j,mem_enum _ _,List.mem_singleton.mpr rfl⟩⟩⟩
  | resT a i j k =>
    iterate 3 apply Or.inl
    apply Or.inr
    simp only [part1,List.mem_append]
    apply Or.inr
    unfold orderResT
    exact List.mem_flatMap.mpr ⟨a,mem_enum _ _,List.mem_flatMap.mpr ⟨i,mem_enum _ _,List.mem_flatMap.mpr ⟨j,mem_enum _ _,List.mem_flatMap.mpr ⟨k,mem_enum _ _,List.mem_singleton.mpr rfl⟩⟩⟩⟩
  | uLo a =>
    iterate 2 apply Or.inl
    apply Or.inr
    simp only [part2,List.mem_append]
    iterate 5 apply Or.inl
    unfold orderULo
    exact List.mem_flatMap.mpr ⟨a,mem_enum _ _,List.mem_singleton.mpr rfl⟩
  | uHi a =>
    iterate 2 apply Or.inl
    apply Or.inr
    simp only [part2,List.mem_append]
    iterate 4 apply Or.inl
    apply Or.inr
    unfold orderUHi
    exact List.mem_flatMap.mpr ⟨a,mem_enum _ _,List.mem_singleton.mpr rfl⟩
  | cLo a =>
    iterate 2 apply Or.inl
    apply Or.inr
    simp only [part2,List.mem_append]
    iterate 3 apply Or.inl
    apply Or.inr
    unfold orderCLo
    exact List.mem_flatMap.mpr ⟨a,mem_enum _ _,List.mem_singleton.mpr rfl⟩
  | cHi a =>
    iterate 2 apply Or.inl
    apply Or.inr
    simp only [part2,List.mem_append]
    iterate 2 apply Or.inl
    apply Or.inr
    unfold orderCHi
    exact List.mem_flatMap.mpr ⟨a,mem_enum _ _,List.mem_singleton.mpr rfl⟩
  | qc a =>
    iterate 2 apply Or.inl
    apply Or.inr
    simp only [part2,List.mem_append]
    iterate 1 apply Or.inl
    apply Or.inr
    unfold orderQc
    exact List.mem_flatMap.mpr ⟨a,mem_enum _ _,List.mem_singleton.mpr rfl⟩
  | psi a =>
    iterate 2 apply Or.inl
    apply Or.inr
    simp only [part2,List.mem_append]
    apply Or.inr
    unfold orderPsi
    exact List.mem_flatMap.mpr ⟨a,mem_enum _ _,List.mem_singleton.mpr rfl⟩
  | own a =>
    iterate 1 apply Or.inl
    apply Or.inr
    simp only [part3,List.mem_append]
    iterate 2 apply Or.inl
    unfold orderOwn
    exact List.mem_flatMap.mpr ⟨a,mem_enum _ _,List.mem_singleton.mpr rfl⟩
  | bessel a =>
    iterate 1 apply Or.inl
    apply Or.inr
    simp only [part3,List.mem_append]
    iterate 1 apply Or.inl
    apply Or.inr
    unfold orderBessel
    exact List.mem_flatMap.mpr ⟨a,mem_enum _ _,List.mem_singleton.mpr rfl⟩
  | tangent a b w =>
    iterate 1 apply Or.inl
    apply Or.inr
    simp only [part3,List.mem_append]
    apply Or.inr
    unfold orderTangent
    exact List.mem_flatMap.mpr ⟨a,mem_enum _ _,List.mem_flatMap.mpr ⟨b,mem_enum _ _,List.mem_flatMap.mpr ⟨w,mem_enum _ _,List.mem_singleton.mpr rfl⟩⟩⟩
  | psd l =>
    apply Or.inr
    simp only [part4,List.mem_append]
    iterate 3 apply Or.inl
    unfold orderPsd
    exact List.mem_flatMap.mpr ⟨l,mem_enum _ _,List.mem_singleton.mpr rfl⟩
  | kernel l i j =>
    apply Or.inr
    simp only [part4,List.mem_append]
    iterate 2 apply Or.inl
    apply Or.inr
    unfold orderKernel
    exact List.mem_flatMap.mpr ⟨l,mem_enum _ _,List.mem_flatMap.mpr ⟨i,mem_enum _ _,List.mem_flatMap.mpr ⟨j,mem_enum _ _,List.mem_singleton.mpr rfl⟩⟩⟩
  | score l w =>
    apply Or.inr
    simp only [part4,List.mem_append]
    iterate 1 apply Or.inl
    apply Or.inr
    unfold orderScore
    exact List.mem_flatMap.mpr ⟨l,mem_enum _ _,List.mem_flatMap.mpr ⟨w,mem_enum _ _,List.mem_singleton.mpr rfl⟩⟩
  | target =>
    apply Or.inr
    simp only [part4,List.mem_append]
    apply Or.inr
    unfold orderTarget
    exact List.mem_singleton.mpr rfl

namespace Data
variable (h : Data R x e g d)
include h

lemma vertex_scan : List.range (width x) = (enum (vertex e)).map fun i => (vertex e i).val := by
  rw [h.vertices,range_order (vertex e)]; rfl

lemma edge_scan : List.range (count x) = (enum e).map fun i => (e i).val := by
  rw [h.size,range_order e]; rfl

lemma grid_scan : List.range (grids x) = (enum g).map fun a => (g a).val := by
  rw [h.ng,range_order g]; rfl

lemma bin_scan : List.range (bins x) = (enum d).map fun j => (d j).val := by
  rw [h.nd,range_order d]; rfl


lemma entriesNn_eq :
    entriesNn x = (orderNn e g d).map (inst x e g d) := by
  simp only [entriesNn,orderNn,h.vertex_scan,
    List.flatMap_map,List.map_flatMap,List.map_cons,List.map_nil,inst]

lemma entriesTri_eq :
    entriesTri x = (orderTri e g d).map (inst x e g d) := by
  simp only [entriesTri,orderTri,h.vertex_scan,
    List.flatMap_map,List.map_flatMap,List.map_cons,List.map_nil,inst]

lemma entriesDiameter_eq :
    entriesDiameter x = (orderDiameter e g d).map (inst x e g d) := by
  simp only [entriesDiameter,orderDiameter,h.vertex_scan,
    List.flatMap_map,List.map_flatMap,List.map_cons,List.map_nil,inst]

lemma entriesLower_eq :
    entriesLower x = (orderLower e g d).map (inst x e g d) := by
  simp only [entriesLower,orderLower,h.edge_scan,
    List.flatMap_map,List.map_flatMap,List.map_cons,List.map_nil,inst]

lemma entriesPrize_eq :
    entriesPrize x = (orderPrize e g d).map (inst x e g d) := by
  simp only [entriesPrize,orderPrize,h.edge_scan,
    List.flatMap_map,List.map_flatMap,List.map_cons,List.map_nil,inst]

lemma entriesEdge_eq :
    entriesEdge x = (orderEdge e g d).map (inst x e g d) := by
  simp only [entriesEdge,orderEdge,h.edge_scan,
    List.flatMap_map,List.map_flatMap,List.map_cons,List.map_nil,inst]

lemma entriesSubN_eq :
    entriesSubN x = (orderSubN e g d).map (inst x e g d) := by
  simp only [entriesSubN,orderSubN,h.grid_scan,h.vertex_scan,
    List.flatMap_map,List.map_flatMap,List.map_cons,List.map_nil,inst]

lemma entriesSubT_eq :
    entriesSubT x = (orderSubT e g d).map (inst x e g d) := by
  simp only [entriesSubT,orderSubT,h.grid_scan,h.vertex_scan,
    List.flatMap_map,List.map_flatMap,List.map_cons,List.map_nil,inst]

lemma entriesResN_eq :
    entriesResN x = (orderResN e g d).map (inst x e g d) := by
  simp only [entriesResN,orderResN,h.grid_scan,h.vertex_scan,
    List.flatMap_map,List.map_flatMap,List.map_cons,List.map_nil,inst]

lemma entriesResT_eq :
    entriesResT x = (orderResT e g d).map (inst x e g d) := by
  simp only [entriesResT,orderResT,h.grid_scan,h.vertex_scan,
    List.flatMap_map,List.map_flatMap,List.map_cons,List.map_nil,inst]

lemma entriesULo_eq :
    entriesULo x = (orderULo e g d).map (inst x e g d) := by
  simp only [entriesULo,orderULo,h.grid_scan,
    List.flatMap_map,List.map_flatMap,List.map_cons,List.map_nil,inst]

lemma entriesUHi_eq :
    entriesUHi x = (orderUHi e g d).map (inst x e g d) := by
  simp only [entriesUHi,orderUHi,h.grid_scan,
    List.flatMap_map,List.map_flatMap,List.map_cons,List.map_nil,inst]

lemma entriesCLo_eq :
    entriesCLo x = (orderCLo e g d).map (inst x e g d) := by
  simp only [entriesCLo,orderCLo,h.grid_scan,
    List.flatMap_map,List.map_flatMap,List.map_cons,List.map_nil,inst]

lemma entriesCHi_eq :
    entriesCHi x = (orderCHi e g d).map (inst x e g d) := by
  simp only [entriesCHi,orderCHi,h.grid_scan,
    List.flatMap_map,List.map_flatMap,List.map_cons,List.map_nil,inst]

lemma entriesQc_eq :
    entriesQc x = (orderQc e g d).map (inst x e g d) := by
  simp only [entriesQc,orderQc,h.grid_scan,
    List.flatMap_map,List.map_flatMap,List.map_cons,List.map_nil,inst]

lemma entriesPsi_eq :
    entriesPsi x = (orderPsi e g d).map (inst x e g d) := by
  simp only [entriesPsi,orderPsi,h.grid_scan,
    List.flatMap_map,List.map_flatMap,List.map_cons,List.map_nil,inst]

lemma entriesOwn_eq :
    entriesOwn x = (orderOwn e g d).map (inst x e g d) := by
  simp only [entriesOwn,orderOwn,h.grid_scan,
    List.flatMap_map,List.map_flatMap,List.map_cons,List.map_nil,inst]

lemma entriesBessel_eq :
    entriesBessel x = (orderBessel e g d).map (inst x e g d) := by
  simp only [entriesBessel,orderBessel,h.grid_scan,
    List.flatMap_map,List.map_flatMap,List.map_cons,List.map_nil,inst]

lemma entriesTangent_eq :
    entriesTangent x = (orderTangent e g d).map (inst x e g d) := by
  simp only [entriesTangent,orderTangent,h.grid_scan,h.edge_scan,
    List.flatMap_map,List.map_flatMap,List.map_cons,List.map_nil,inst]

lemma entriesPsd_eq :
    entriesPsd x = (orderPsd e g d).map (inst x e g d) := by
  simp only [entriesPsd,orderPsd,h.bin_scan,
    List.flatMap_map,List.map_flatMap,List.map_cons,List.map_nil,inst]

lemma entriesKernel_eq :
    entriesKernel x = (orderKernel e g d).map (inst x e g d) := by
  simp only [entriesKernel,orderKernel,h.bin_scan,h.vertex_scan,
    List.flatMap_map,List.map_flatMap,List.map_cons,List.map_nil,inst]

lemma entriesScore_eq :
    entriesScore x = (orderScore e g d).map (inst x e g d) := by
  simp only [entriesScore,orderScore,h.bin_scan,h.edge_scan,
    List.flatMap_map,List.map_flatMap,List.map_cons,List.map_nil,inst]

omit h in
lemma entriesTarget_eq :
    entriesTarget x = (orderTarget e g d).map (inst x e g d) := by
  simp only [entriesTarget,orderTarget,
    List.map_cons,List.map_nil,inst]

lemma set0_eq : set0 x = (part0 e g d).map (inst x e g d) := by
  simp only [set0,part0,List.map_append,h.entriesNn_eq,h.entriesTri_eq,h.entriesDiameter_eq,h.entriesLower_eq,h.entriesPrize_eq,h.entriesEdge_eq]

lemma set1_eq : set1 x = (part1 e g d).map (inst x e g d) := by
  simp only [set1,part1,List.map_append,h.entriesSubN_eq,h.entriesSubT_eq,h.entriesResN_eq,h.entriesResT_eq]

lemma set2_eq : set2 x = (part2 e g d).map (inst x e g d) := by
  simp only [set2,part2,List.map_append,h.entriesULo_eq,h.entriesUHi_eq,h.entriesCLo_eq,h.entriesCHi_eq,h.entriesQc_eq,h.entriesPsi_eq]

lemma set3_eq : set3 x = (part3 e g d).map (inst x e g d) := by
  simp only [set3,part3,List.map_append,h.entriesOwn_eq,h.entriesBessel_eq,h.entriesTangent_eq]

lemma set4_eq : set4 x = (part4 e g d).map (inst x e g d) := by
  simp only [set4,part4,List.map_append,h.entriesPsd_eq,h.entriesKernel_eq,h.entriesScore_eq,entriesTarget_eq (e := e) (g := g) (d := d)]

lemma templates_eq : templates x = (order e g d).map (inst x e g d) := by
  simp only [templates,order,List.map_append,h.set0_eq,h.set1_eq,h.set2_eq,h.set3_eq,h.set4_eq]

end Data
end ThinTrees.ExecTemplate
