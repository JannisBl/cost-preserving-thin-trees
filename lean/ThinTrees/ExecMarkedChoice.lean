module

public import ThinTrees.ExecFaceVisit

@[expose] public section

/-! # The marked-edge machine on an ordered geometric instance

This is the algorithm used both by the standalone marked estimate and
by the response of each color class in the auxiliary-form algorithm.
The list carries the oriented ends and the address of each record.
-/

namespace ThinTrees.Runtime.MarkedRun
open Turing.MultiTapeTM ComputableInPolyTime Centers
open Deletion.Metric (table)
open Deletion.Visit (Sound visit)
open Form Refined Marked.Instance Finset

abbrev Task := Setup × List Mark
abbrev encTask := encProd encSetup encMarks

def select (u : Task) : Requests :=
  (List.range u.1.2.2.length).map (sitePairs u.1.2.1 u.2)

def check (B : DenseLP.Machine) (u : Task) :=
  visit B (convert u.1 (select u))

theorem select_time : ComputableInPolyTime select encTask encRequests := by
  have h := fst encSetup encMarks
  have z := mapWith sitePairs_time (h.snd'.fst'.prod (snd encSetup encMarks))
    (range.comp h.snd'.snd'.length_list')
  exact z

theorem check_time (B : DenseLP.Machine) : ComputableInPolyTime (check B) encTask
    Deletion.Visit.encOut :=
  (Deletion.Visit.visit_time B).comp (convert_time.comp ((fst encSetup encMarks).prod select_time))

noncomputable section
variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
    {A : Refined T} {I : Type} [Fintype I] [DecidableEq I]
    {M : Marked.Instance I (Fin A.q) (Vertex n)}

def task (A : Refined T) {M : Marked.Instance I (Fin A.q) (Vertex n)} (a : Chart M) : Task :=
  ((t,a.D,sites A),a.order.elems.map a.e)

/-- Independent of panel prices and of the source of the metric.
The successful estimate is for the same list that is tested. -/
theorem choice_spec (B : DenseLP.Machine) (a : Chart M) (r : I → A.pool.Edge)
    (hidx : ∀ i, (a.e i).2.2.2 = (r i).2.val)
    (hcolor : ∀ i, M.color i = (r i).1)
    (hpair : ∀ z, (univ.filter (fun i => r i = z)).card ≤ 2)
    (hend : ∀ i, (M.x i = G.src (A.pool.label (r i)) ∧ M.y i = G.dst (A.pool.label (r i))) ∨
          (M.y i = G.src (A.pool.label (r i)) ∧ M.x i = G.dst (A.pool.label (r i))))
    (d : Vertex n → Vertex n → ℚ) (hD : a.D = table d)
    (ha : M.A = T.load) (hk : M.κ = (kappa t : ℝ)) (hl : M.D = Form.length T M.d)
    (h : Gate t) :
    ∃ (L : Selection M) (s : ∀ f, Fin (L.S f).card ≃ ↥(L.S f)),
      select (task A a) = matchesOn L s a.e ∧ Sound A (Certified L) (check B (task A a)) := by
  obtain ⟨L,s,hs⟩ := a.selection
  have hu : select (task A a) = matchesOn L s a.e := by
    simp only [select,task,sites,List.length_ofFn,tabulate_eq]
    exact congrArg List.ofFn (funext hs)
  obtain ⟨D,hd,hy⟩ := convert_spec L s a.e r hidx hcolor hpair hend d
  have he (i j) : (d i j:ℝ) = M.d i j := by
    rw [← a.dist,hD]
    simp only [Deletion.Metric.read,table,lookup]
  refine ⟨L,s,hu,?_⟩
  rw [check,hu,show (task A a).1 = (t,table d,sites A) by simp only [task,hD],hy]
  exact visit_spec L ha hk B ⟨r,hcolor,hpair,hend⟩ a.geom hl D hd d he h

end
end ThinTrees.Runtime.MarkedRun
