module

public import ThinTrees.ProductPrepare
public import ThinTrees.CostTimeExecution

@[expose] public section

/-! # Work and bit bounds for the initial product of quotient graphs

Record the complete integer minimum cut trace. At a terminal graph,
charge one mask scan, one rank scan and two endpoint reads per
retained label. At a split, charge the concatenation of both lists of
factor indices. The same trace serves subsequent independence tests.
-/

namespace ThinTrees.FaceAlgorithm
open CostLP Finset Marginal

variable {n m : ℕ}

namespace Layout

theorem node_count (P : Formulation m) : 2*(extract P).count = P.nodes+1 := by
  induction P with
  | leaf n G Z => rfl
  | split D L R hl hr =>
    simp only [extract, join, Formulation.nodes]
    omega

theorem order_le (P : Formulation m) :
    ∀ i, (extract P).nv i ≤ P.maxOrder := by
  induction P with
  | leaf n G Z => exact fun _ => le_rfl
  | split D L R hl hr =>
    rintro (i|j)
    · exact (hl i).trans (le_max_left _ _)
    · exact (hr j).trans (le_max_right _ _)

def readout : Formulation m → Layout m × ℕ
  | .leaf _ H Z => (single H Zᶜ, m + Zᶜ.card*(m+2) + 1)
  | .split _ L R =>
    let l := readout L
    let r := readout R
    (join l.1 r.1, l.2 + r.2 + l.1.count + r.1.count + 1)

theorem readout_eq (P : Formulation m) : (readout P).1 = extract P := by
  induction P with
  | leaf => rfl
  | split _ _ _ hl hr => simp only [readout,extract,hl,hr]

def work (P : Formulation m) := (readout P).2

theorem work_le (P : Formulation m) (hn : P.nodes ≤ n) :
    work P ≤ P.nodes * (m + m*(m+2) + n + 1) := by
  unfold work
  induction P with
  | leaf v H Z =>
    have hs : Zᶜ.card ≤ m := by simpa using card_le_univ Zᶜ
    have hh := Nat.mul_le_mul_right (m+2) hs
    simp only [readout,Formulation.nodes,one_mul]
    omega
  | split D L R hl hr =>
    rw [Formulation.nodes] at hn
    have hq := node_count L
    have hp := node_count R
    have h1 := hl (by omega)
    have h2 := hr (by omega)
    simp only [readout,Formulation.nodes,readout_eq,add_mul,one_mul]
    omega

end Layout

def prepareBound (n m : ℕ) :=
  CutRoutine.workBound n m + 2*(n+1)*(m + m*(m+2) + 2*(n+1) + 1)

variable (D : IntegerCut.Solver) (G : Graph (n+1) m) (z : QVector m) (hz : real z ∈ G.poly)

structure Preparation : Prop where
  count : (prepare D G z hz).q ≤ max 1 n
  order : ∀ i, (prepare D G z hz).nv i ≤ n+1
  labels : ∑ i, (prepare D G z hz).ne i ≤ m
  positive : ∀ e, 0 < z ((prepare D G z hz).label e)
  calls : ((productTrace D G z).2.map fun B => B.answers.length).sum ≤ cutCount (n+1)
  scans : ((productTrace D G z).2.map Page.work).sum +
    Layout.work (productTrace D G z).1 ≤ prepareBound (n+1) m
  pages : ∀ P ∈ (productTrace D G z).2, P.Good (IntegerCut.routine D m) (n+1) (Marginal.bits z)
  inputs : ∀ P ∈ (productTrace D G z).2, ∀ t C, (t,C) ∈ P.answers →
    let H := IntegerCut.data P.G P.x t
    (∀ a, (H a).2.2 ≤ 2^capacityBits (n+1) m (Marginal.bits z)) ∧
      C = D.solve H ∧ ∀ U, IntegerCut.value H C ≤ IntegerCut.value H U
  test : ∀ I, let v := (productTrace D G z).1.measured univ I
    (v.1 = true ↔ I ∈ independentSets (G.faceBases (real z))) ∧ v.2 ≤ scanCount (n+1) m
  independence : ∀ I, (productTrace D G z).1.test univ I = true ↔
    I ∈ independentSets (G.faceBases (real z))

theorem prepare_bounds : Preparation D G z hz := by
  let L := IntegerCut.routine D m
  have hn := Nat.zero_lt_succ n
  have hb := built L hn hz le_rfl
  have ht := L.traced hb
  have hp : (productTrace D G z).1 = (L.build (n+1) G z).1 := ht.product
  have hsize := L.size_rec (n+1) hz hn le_rfl le_rfl
  refine ⟨?_,?_,?_,?_,ht.solves.le.trans hb.calls,?_,ht.good,?_,?_,?_⟩
  · change (Layout.extract (productTrace D G z).1).count ≤ _
    rw [hp]
    have hq := Layout.node_count (L.build (n+1) G z).1
    have h := hsize.2.1
    unfold CutRoutine.batches at h
    omega
  · intro i
    exact (Layout.order_le _ _).trans (hp ▸ hsize.2.2)
  · let P := prepare D G z hz
    simpa [Fintype.card_sigma] using Fintype.card_le_of_injective P.label P.label.injective
  · rintro ⟨i,e⟩
    have h := (trace_valid D hn hz).pos ((Layout.extract (productTrace D G z).1).key i) e
    unfold real at h
    exact_mod_cast h
  · apply Nat.add_le_add ht.work
    have hnodes : (productTrace D G z).1.nodes ≤ 2*(n+1+1) := by rw [hp]; exact hb.nodes
    exact (Layout.work_le _ hnodes).trans (Nat.mul_le_mul_right _ hnodes)
  · exact fun P hP => IntegerCut.page_inputs D (ht.good P hP)
  · rw [hp]
    exact hb.test
  rw [hp]
  exact hb.formulation.independence hn hz

/-- A common polynomial for preprocessing, the dimensions and capacities
of its network inputs, and one subsequent independence test. -/
def preparationSize (n m b : ℕ) :=
  prepareBound n m + cutCount n + (n+m+2) + (3*n+3*m) +
    (capacityBits n m b + 1) + scanCount n m

theorem preparationSize_poly : Time.Poly (fun k => preparationSize k k k) := by
  unfold preparationSize prepareBound cutCount capacityBits scanCount independentBound
    CutRoutine.workBound Page.pageBound
  repeat' first | exact Time.Poly.id | exact Time.Poly.const _ | apply Time.Poly.add
                | apply Time.Poly.mul

theorem preparationSize_le {b k : ℕ} (hn : n ≤ k) (hm : m ≤ k) (hb : b ≤ k) :
    preparationSize n m b ≤ preparationSize k k k := by
  unfold preparationSize prepareBound cutCount capacityBits scanCount independentBound
    CutRoutine.workBound Page.pageBound
  gcongr

end ThinTrees.FaceAlgorithm
