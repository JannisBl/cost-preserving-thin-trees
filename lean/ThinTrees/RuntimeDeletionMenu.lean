module

public import ThinTrees.RuntimeDeletionBallsTime
public import ThinTrees.BatchVerdict

@[expose] public section

/-! # Inspecting all selected classes of a rational response

Each class supplies the distance table, quotient bags, and the ordered
matching at each quotient. Check all attained balls before its matched
pairs. Return the first split or stop. An empty answer is a proof of
all the tests required in the marked-class reduction.
-/

namespace ThinTrees.Runtime.Deletion.Visit

open Refined Form Finset DenseLP Turing.MultiTapeTM ComputableInPolyTime
open Round (ids)

abbrev Input := ℕ × List Batch
abbrev encInput := encProd encUnary (encList encBatch)

def run (B : Machine) (x : Input) : Out :=
  if Refined.gate x.1 then (x.2.flatMap (visit B)).take 1 else stopped

theorem run_time (B : Machine) : ComputableInPolyTime (run B) encInput encOut := by
  have ht := Guard.gate_time.comp (fst encUnary (encList encBatch))
  have hv := flatMapWithInput (f := fun _ => visit B) (snd encUnary (encList encBatch))
    ((visit_time B).comp (snd encInput encBatch))
  exact ht.ite (listTakeWithInput hv (const 1)) (const stopped)

section Spec
open scoped Classical
variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  {A : Refined T} {R : Panel A.pool}
  (C : Form.Class A.pool (totalTest (asBlocks R)) (Form.eps T) (Prices.w (asBlocks R)))

theorem visit_spec (B : Machine)
    (D : Refined.Matching C) (hd : Refined.proper C D) (d : Vertex n → Vertex n → ℚ)
    (he : ∀ i j, (d i j:ℝ) = C.M.d i j) (h : Refined.Gate t) :
    Sound A C.Passed (visit B (batch A D d)) := by
  unfold visit
  rcases balls_spec A D d with ⟨hb,hb'⟩|⟨hb,hb'⟩|⟨i,U,W,hb,hb'⟩
  · simp only [hb,List.length_nil,ite_true]
    have hp := A.runBalls_spec C.M C.marks C.load C.k C.geom h.large h.saving
    rw [← A.ballsQ_eq he,hb'] at hp
    exact (sites_spec A D d B).imp_left (fun hh =>
      ⟨hh.1,Refined.all_pairs C D hd h hh.2,hp⟩)
  · rw [hb]
    exact .inr (.inl ⟨rfl,hb'⟩)
  rw [hb]
  exact .inr (.inr ⟨i,U,W,rfl,hb'⟩)

variable (F : Refined.Menu R) (D : ∀ j, Refined.Matching (F.items j))
  (d : Vertex n → Vertex n → ℚ)

noncomputable def requests : Input := (t,List.ofFn fun j => batch A (D j) d)

theorem run_spec (B : Machine)
    (hd : ∀ j, Refined.proper (F.items j) (D j))
    (he : ∀ j i k, (d i k:ℝ) = (F.items j).M.d i k) :
    Sound A F.Passed (run B (requests F D d)) := by
  unfold requests run
  by_cases ht : Refined.gate t = true
  · rw [ite_eq_left ht]
    have hv := fun j => visit_spec (F.items j) B (D j) (hd j) d (he j) ((Refined.gate_iff t).mp ht)
    rw [List.ofFn_eq_map,List.flatMap_map]
    have hh := every A (List.finRange F.count) _ _ hv
    exact hh.imp_left (fun h => ⟨h.1,fun j => h.2 j (List.mem_finRange j)⟩)
  rw [ite_eq_right ht]
  exact .inr (.inl ⟨rfl,fun h => ht ((Refined.gate_iff t).mpr h.1)⟩)

theorem menu_time (B : Machine) : RunsInPolyTime encInput encOut (run B) ∧
    ∀ᶠ t : ℕ in Filter.atTop,
    ∀ {n m : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
      {A : Refined T} {R : Panel A.pool} (F : Refined.Menu R)
      (D : ∀ j, Refined.Matching (F.items j)) (d : Vertex n → Vertex n → ℚ),
      (∀ j, Refined.proper (F.items j) (D j)) →
      (∀ j i k, (d i k:ℝ) = (F.items j).M.d i k) →
      let z := run B (requests F D d)
      (z = [] ∧ F.Passed) ∨
      ∃ (i : Fin A.q), ∃ U W, z = found i.val (ids U) (ids W) ∧ (A.site i).Test t (tau t) U W := by
  refine ⟨runs_iff.mpr (run_time B),?_⟩
  filter_upwards [Site.tau_small,Site.saving,Site.Demand.small_loss] with t ht hs hl
  intro n m G x T A R F D d hd he
  rcases run_spec F D d B hd he with hp|⟨_,h⟩|hh
  · exact .inl hp
  · exact (h ⟨⟨ht.1,ht.2,hs.2⟩,hl⟩).elim
  exact .inr hh

end Spec

noncomputable section
open Form.Prices.Center
open scoped Classical
variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  {A : Refined T} (R : Panel A.pool) (h : Gate t) (hn : 0 < n)
  (hQ : Form.Test (asBlocks R)) (ht : Form.Triangle (totalTest (asBlocks R)) (Form.eps T))

/-- The demands in the mathematical menu, with the order used by `checkAt`. -/
def demands (j : Fin (menuAt R h hn hQ ht).count) :
    Matching ((menuAt R h hn hQ ht).items j) :=
  let hd := Form.Prices.metric hQ hn h.pos ht
  demand A (represents R) h.pos hn hd hQ (allEdges A.pool) j

theorem demands_proper (j : Fin (menuAt R h hn hQ ht).count) :
    proper ((menuAt R h hn hQ ht).items j) (demands R h hn hQ ht j) :=
  uses A (represents R) h.pos hn (Form.Prices.metric hQ hn h.pos ht) hQ (allEdges A.pool) j

theorem menuAt_spec (B : Machine) :
    Sound A (menuAt R h hn hQ ht).Passed
      (run B (requests (menuAt R h hn hQ ht) (demands R h hn hQ ht)
        (Form.Prices.distQ (dataQ R)))) := by
  refine run_spec (menuAt R h hn hQ ht) (demands R h hn hQ ht)
    (Form.Prices.distQ (dataQ R)) B (demands_proper R h hn hQ ht) ?_
  intro j i k
  rw [((menuAt R h hn hQ ht).items j).metric]
  exact (represents R).distance i k

end
end ThinTrees.Runtime.Deletion.Visit
