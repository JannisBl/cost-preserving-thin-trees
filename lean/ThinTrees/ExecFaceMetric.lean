module

public import ThinTrees.ExecFacePrepare
public import ThinTrees.ExecFaceSafe

@[expose] public section

/-! # The complete response to a metric rational panel

Compute all class demands from the panel in the supplied edge order.
The list of arcs for each site is shared between the site tests and
the rational triangle sum. An empty status means that all classes
passed. The returned matrix then includes the original Laplacian.
-/

namespace ThinTrees.Runtime.Centers
open Turing.MultiTapeTM ComputableInPolyTime
open Deletion.Metric (Table encTable table total total_time total_eq)
open Deletion.Visit (Sound Out encOut visit)
open Form Refined

abbrev Query := Core × Table
abbrev Answer := Out × Table
abbrev encQuery := encProd encCore encTable
abbrev encAnswer := encProd encOut encTable

def requests (p : Core) :=
  (List.range (Prices.Center.quotaQ p.1.1.2.1)).map (prepare p)

def status (B : DenseLP.Machine) (p : Core) : Out :=
  Deletion.Visit.run B (p.1.1.2.1,(requests p).map (convert (setup p)))

def matrix (p : Core) :=
  best (total p.1.1) ((requests p).map (response p.1.1.1 p.1.1.2.1))

def metric (B : DenseLP.Machine) (x : Query) : Answer :=
  (status B x.1,plus x.2 (matrix x.1))

theorem requests_time : ComputableInPolyTime requests encCore (encList encRequests) := by
  have ht := (fst encPanel encSites).fst'.snd'.fst'
  have hc := range.comp (quota_time.comp ht)
  have hv := mapWith prepare_time (id' (encIn := encCore)) hc
  exact hv

theorem status_time (B : DenseLP.Machine) :
    ComputableInPolyTime (status B) encCore encOut := by
  have ht := (fst encPanel encSites).fst'.snd'.fst'
  have hl := mapWith convert_time setup_time requests_time
  have hr := (Deletion.Visit.run_time B).comp (ht.prod hl)
  exact hr

theorem matrix_time : ComputableInPolyTime matrix encCore encTable := by
  have h := (fst encPanel encSites).fst'
  have hl := mapWith response_time (h.fst'.prod h.snd'.fst') requests_time
  have hv := best_time.comp ((total_time.comp h).prod hl)
  exact hv

theorem metric_time (B : DenseLP.Machine) :
    ComputableInPolyTime (metric B) encQuery encAnswer := by
  have hp := fst encCore encTable
  have hy := plus_time.comp ((snd encCore encTable).prod (matrix_time.comp hp))
  exact ((status_time B).comp hp).prod hy

noncomputable section
variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  {A : Refined T} (U : LeafLP.Order A.pool.Edge) (R : Refined.Panel A.pool)
  (hn : 0 < n) (hQ : Test (asBlocks R))
  (ht : Triangle (totalTest (asBlocks R)) (Form.eps T))

def query (U : LeafLP.Order A.pool.Edge) (R : Refined.Panel A.pool) : Query :=
  (core U R,table (lapQ T))

def splitCode (w : Fault A) : Out :=
  Deletion.Visit.found w.index.val (Deletion.Round.ids w.left) (Deletion.Round.ids w.right)

theorem total_cast :
    total (core U R).1.1 = table (totalQ R) := by
  rw [core,panel,total_eq]
  suffices Prices.sumQ (dataQ R) = totalQ R by rw [this]
  funext i j
  simp [Prices.sumQ,dataQ,totalQ,Matrix.sum_apply]

include hn hQ ht

theorem metric_sound (B : DenseLP.Machine) :
    let z := metric B (query U R)
    Sound A (∃ X : QMat n, z.2 = table X ∧ Safe R X) z.1 := by
  let p := core U R
  change Sound A (∃ X : QMat n, plus (table (lapQ T)) (matrix p) = table X ∧ Safe R X)
    (Deletion.Visit.run B (t,(requests p).map (convert (setup p))))
  rw [Deletion.Visit.run]
  by_cases h : Refined.gate t = true
  case neg =>
    rw [ite_eq_right h]
    exact .inr (.inl ⟨rfl,fun hv => h ((Refined.gate_iff t).mpr hv.1)⟩)
  rw [ite_eq_left h]
  let g := (Refined.gate_iff t).mp h
  let F := menu U g hn hQ ht
  choose X hX hw using prepare_spec U g hn hQ ht B
  have hr : requests p = (List.finRange F.count).map fun i => prepare p i.val := by
    rw [requests,tabulate_eq,← List.ofFn_eq_map]
    rfl
  rw [hr,List.map_map,List.flatMap_map]
  have hs := Deletion.Visit.every A (List.finRange F.count) _ _ hw
  refine hs.imp_left (fun hh => ⟨hh.1,?_⟩)
  have hp : ∀ j, Passed (F.items j) (X j) := fun j => hh.2 j (List.mem_finRange _)
  have hv : (requests p).map (response n t) = List.ofFn fun i => table (X i) := by
    rw [hr,List.map_map,List.ofFn_eq_map]
    exact List.map_congr_left fun j _ => hX j
  obtain ⟨W,hm,hor,hzero,hmax⟩ := best_spec R X
  have he : matrix p = table W := by
    change best (total (core U R).1.1) ((requests p).map (response n t)) = _
    rw [total_cast,hv,hm]
  refine ⟨lapQ T + W,?_,max_safe F X W hp hor hzero hmax hQ hn g.pos⟩
  rw [he,plus_eq]

theorem metric_spec (B : DenseLP.Machine) :
    let z := metric B (query U R)
    (z.1 = [] ∧ ∃ X : QMat n, z.2 = table X ∧ Safe R X) ∨
    (z.1 = Deletion.Visit.stopped ∧ ¬ Favorable t) ∨ ∃ w : Fault A, z.1 = splitCode w := by
  intro z
  rcases metric_sound U R hn hQ ht B with hp|⟨he,h⟩|⟨i,u,w,he,hw⟩
  · exact .inl hp
  · exact .inr (.inl ⟨he,fun hf => h ⟨hf.gate,hf.demand⟩⟩)
  exact .inr (.inr ⟨⟨i,u,w,hw⟩,he⟩)

end
end ThinTrees.Runtime.Centers
