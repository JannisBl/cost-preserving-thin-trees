module

public import ThinTrees.SigningTimeSites
public import ThinTrees.CostTimeExecution
public import ThinTrees.FormWidth

@[expose] public section

/-! # Size and cut trace of the initial sites

The input coordinates are usage/t, even when the point x whose face
we are preserving has much larger denominators. The trace contains the
integer instances that supplied the tight sets. Its cost also charges
the t by m input table, copies, and every bag merge.
-/

noncomputable section
namespace ThinTrees.Refined
open CostLP Marginal FaceAlgorithm

variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m}
  (D : IntegerCut.Solver) (T : Pack G x t)

def siteWork (hn : 0 < n) (ht : 0 < t) :=
  let pages := (productTrace D G (average T)).2
  t*m + (initialStage D T hn ht).calls + (pages.map Page.work).sum +
    pages.length*(n+1)^3 + Fintype.card (initial D T hn ht).pool.Edge

def siteBound (N : ℕ) :=
  N*N + cutCount (N+1) + CutRoutine.workBound (N+1) N +
    2*(N+1+1)*(N+1)^3 + N*N

theorem siteBound_poly : Time.Poly siteBound := by
  change Time.Poly (fun N => siteBound N)
  simp only [siteBound,cutCount,CutRoutine.workBound,Page.pageBound]
  repeat' first | exact Time.Poly.id | exact Time.Poly.const _ |
    apply Time.Poly.add | apply Time.Poly.mul

theorem initial_cost (hn : 0 < n) (ht : 0 < t) :
    let z := average T
    let pages := (productTrace D G z).2
    Marginal.bits z ≤ t+1 ∧
    (initialStage D T hn ht).calls = (pages.map fun B => B.answers.length).sum ∧
    (initialStage D T hn ht).calls ≤ cutCount (n+1) ∧
    (initial D T hn ht).q ≤ n ∧ Fintype.card (initial D T hn ht).pool.Edge ≤ t*n ∧
    siteWork D T hn ht ≤ siteBound (n+m+t) ∧
    ∀ P ∈ pages, ∀ u C, (u,C) ∈ P.answers →
      let H := IntegerCut.data P.G P.x u
      (∀ a, (H a).2.2 ≤ 2^capacityBits (n+1) m (t+1)) ∧
      C = D.solve H ∧ ∀ U, IntegerCut.value H C ≤ IntegerCut.value H U := by
  let L := IntegerCut.routine D m
  obtain ⟨hx,_,hb⟩ := average_spec T ht
  have h := built L (by omega) hx.1 hb
  have ha := L.traced h
  have he := (initialStage D T hn ht).exactCalls
  have hc := he.le.trans h.calls
  have hsize := (initial D T hn ht).pool.edge_count
  refine ⟨hb,he.trans ha.solves.symm,hc,(initial D T hn ht).size,hsize,?_,
    fun P hP => IntegerCut.page_inputs D (ha.good P hP)⟩
  have hw := ha.work
  have hp := ha.pages
  have hn' : n ≤ n+m+t := by omega
  have hm' : m ≤ n+m+t := by omega
  have ht' : t ≤ n+m+t := by omega
  refine le_trans (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (le_refl (t*m)) hc) hw)
      (Nat.mul_le_mul_right ((n+1)^3) hp)) hsize) ?_
  simp only [siteBound,cutCount,CutRoutine.workBound,Page.pageBound]
  gcongr

end ThinTrees.Refined
