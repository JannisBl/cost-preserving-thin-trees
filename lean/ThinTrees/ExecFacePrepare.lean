module

public import ThinTrees.ExecMarkedChoice

@[expose] public section

/-! # Generate and certify the complete problem for one color class -/

namespace ThinTrees.Runtime.Centers
open Turing.MultiTapeTM ComputableInPolyTime
open Deletion.Metric (Table encTable table distances distances_eq)
open Deletion.Visit (Sound visit)
open Form Refined Marked.Instance Finset
open Form.Prices.Center (classes source source_spec)

abbrev Core := Panel × Sites
abbrev encCore := encProd encPanel encSites

def setup (p : Core) : Setup := (p.1.1.2.1,distances p.1.1,p.2)

def prepare (p : Core) (c : ℕ) : Requests :=
  (List.range p.2.length).map (sitePairs (distances p.1.1) (members p.1 c))

theorem setup_time : ComputableInPolyTime setup encCore encSetup := by
  have h := (fst encPanel encSites).fst'
  exact h.snd'.fst'.prod ((Deletion.Metric.distances_time.comp h).prod (snd _ _))

theorem prepare_time : ComputableInPolyTime (fun p => prepare p.1 p.2)
    (encProd encCore encUnary) encRequests := by
  have h := fst encCore encUnary
  have m := members_time.comp (h.fst'.prod (snd encCore encUnary))
  have z := MarkedRun.select_time.comp ((setup_time.comp h).prod m)
  exact z

noncomputable section
variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  {A : Refined T} {R : Refined.Panel A.pool}

def core (U : LeafLP.Order A.pool.Edge) (R : Refined.Panel A.pool) : Core :=
  (panel U (dataQ R),sites A)

section Generic
variable (B : DenseLP.Machine)
  (C : Form.Class A.pool (totalTest (asBlocks R)) (Form.eps T) (Prices.w (asBlocks R)))
  [DecidableEq C.I] (a : Chart C.M) (r : C.I → A.pool.Edge)
  (hidx : ∀ i, (a.e i).2.2.2 = (r i).2.val)
  (hcolor : ∀ i, C.M.color i = (r i).1)
  (hpair : ∀ z, (univ.filter (fun i => r i = z)).card ≤ 2)
  (hend : ∀ i, (C.M.x i = G.src (A.pool.label (r i)) ∧ C.M.y i = G.dst (A.pool.label (r i))) ∨
        (C.M.y i = G.src (A.pool.label (r i)) ∧ C.M.x i = G.dst (A.pool.label (r i))))
  (d : Vertex n → Vertex n → ℚ) (he : a.D = table d)
  (h : Gate t) (hn : 0 < n) (hQ : Test (asBlocks R))

include hidx hcolor hpair hend he h hn hQ in
theorem class_spec :
    let u := List.ofFn fun f : Fin A.q =>
      sitePairs a.D (a.order.elems.map a.e) f.val
    ∃ X : QMat n, response n t u = table X ∧
      Sound A (Passed C X) (visit B (convert (t,table d,sites A) u)) := by
  intro u
  obtain ⟨L,s,hu,hw⟩ := MarkedRun.choice_spec (A := A) B a r hidx hcolor hpair hend d
    he C.load C.k C.length_eq h
  have hu' : u = MarkedRun.select (MarkedRun.task A a) := by
    simp only [MarkedRun.select,MarkedRun.task,sites,List.length_ofFn,tabulate_eq,u]
  refine ⟨weighted t L,?_,?_⟩
  · rw [hu',hu]
    exact response_eq a L s t
  rw [MarkedRun.check,show (MarkedRun.task A a).1 = (t,table d,sites A) by
    simp only [MarkedRun.task,he],← hu'] at hw
  exact hw.imp_left (fun hz => ⟨hz.1,weighted_spec C L hz.2 (price_nn hQ) (Form.eps_pos T hn h.pos).le⟩)

end Generic

variable (U : LeafLP.Order A.pool.Edge) (h : Gate t) (hn : 0 < n)
  (hQ : Test (asBlocks R)) (ht : Triangle (totalTest (asBlocks R)) (Form.eps T))

abbrev menu (U : LeafLP.Order A.pool.Edge) (h : Gate t) (hn : 0 < n)
    (hQ : Test (asBlocks R)) (ht : Triangle (totalTest (asBlocks R)) (Form.eps T)) : Menu R :=
  classes (represents R) h.pos hn (Prices.metric hQ hn h.pos ht) hQ U.all

theorem prepare_spec (B : DenseLP.Machine) (c : Fin (menu U h hn hQ ht).count) :
    let p := core U R
    let u := prepare p c.val
    ∃ X : QMat n, response n t u = table X ∧
      Sound A (Passed ((menu U h hn hQ ht).items c) X) (visit B (convert (setup p) u)) := by
  intro p u
  let hd := Prices.metric hQ hn h.pos ht
  let C := (menu U h hn hQ ht).items c
  let e : C.I → Mark := item U (represents R) h.pos hn hd hQ c
  obtain ⟨v,hv⟩ := members_order U (represents R) h.pos hn hd hQ c
  let d := Prices.distQ (dataQ R)
  have he (i j) : (d i j:ℝ) = C.M.d i j := (represents R).distance i j
  let a : Chart C.M := {
    order := v
    e := e
    D := table d
    x := fun _ => rfl
    y := fun _ => rfl
    site := fun _ => rfl
    price := fun i => Prices.BinScan.power_eq _
    bin := fun _ => rfl
    dist := fun i j => by simp only [Deletion.Metric.read,table,lookup]; exact he i j
    geom := C.geom }
  have hu : u = List.ofFn fun f : Fin A.q => sitePairs a.D (a.order.elems.map a.e) f.val := by
    change prepare (core U R) c.val = _
    simp only [prepare,core,sites,List.length_ofFn,tabulate_eq,hv]
    change List.ofFn (fun f : Fin A.q => sitePairs
      (distances (Deletion.Metric.data U (dataQ R))) (v.elems.map e) f.val) = _
    rw [distances_eq]
  have hy : setup p = (t,table d,sites A) := by
    change (t,distances (Deletion.Metric.data U (dataQ R)),sites A) = _
    rw [distances_eq]
  let r := source (represents R) h.pos hn hd hQ U.all c
  have hs := source_spec (represents R) h.pos hn hd hQ U.all c
  classical
  rw [hu,hy]
  exact class_spec B C a r (fun _ => rfl) hs.1 hs.2.1 hs.2.2 d rfl h hn hQ

end
end ThinTrees.Runtime.Centers
