module

public import ThinTrees.EdmondsKarp
public import ThinTrees.CostTimeExecution
public import CslibFrontier.Algorithms.WordRAM.EdmondsKarp.UniformFlow

@[expose] public section

/-! # A uniform Word-RAM implementation of the integer cut solver

The extremal source shore is independent of the maximum flow. This
identifies the actual labels returned by the two CSLib implementations,
even when there are several optimal cuts. The dense input consists of
the number of vertices, the two terminals, and all capacities in row order.
-/

namespace ThinTrees.CostLP.IntegerCut.EK
open Finset Cslib.Algorithms.Lean.MaxFlow
open Cslib.WordRAM (Fits InputFits Runs Program State)
open Cslib.Algorithms.WordRAM.EdmondsKarp
open Cslib.Algorithms.WordRAM.Karger (mem_flattenMatrix_iff)

variable {k n m b : ℕ}

/-- When the cut bound is tight, no residual path can leave the source shore. -/
theorem reachable_subset {N : Network (Fin k)} {S : Finset (Fin k)} (f : N.Flow)
    (hs : N.IsCut S) (he : f.value = N.cutCapacity S) : f.reachableCut ⊆ S := by
  have ht : (∑ u ∈ S, ∑ v ∈ univ \ S, (f.resCap u v : ℤ)) = 0 := by
    simp only [f.resCap_coe,sum_sub_distrib]
    rw [f.value_eq_netFlow_across_cut hs] at he
    simp only [Network.cutCapacity,Nat.cast_sum] at he
    exact sub_eq_zero.mpr he.symm
  intro x hx
  rw [f.mem_reachableCut_iff,Network.Flow.ResReachable] at hx
  induction hx with
  | refl => exact hs.1
  | @tail u v _ hp hu =>
    by_contra hv
    have hv' : v ∈ univ \ S := mem_sdiff.mpr ⟨mem_univ _,hv⟩
    have h := calc
      (f.resCap u v : ℤ) ≤ ∑ z ∈ univ \ S, (f.resCap u z : ℤ) :=
        single_le_sum (f := fun z => (f.resCap u z : ℤ)) (fun _ _ => by omega) hv'
      _ ≤ ∑ a ∈ S, ∑ z ∈ univ \ S, (f.resCap a z : ℤ) :=
        single_le_sum (f := fun a => ∑ z ∈ univ \ S, (f.resCap a z : ℤ))
          (fun _ _ => sum_nonneg fun _ _ => by omega) hu
      _ = 0 := ht
    omega

theorem same_cut {N : Network (Fin k)} (hst : N.s ≠ N.t) (f g : N.Flow)
    (hf : f.IsMaxFlow) (hg : g.IsMaxFlow) : f.reachableCut = g.reachableCut := by
  have h := le_antisymm (hg f) (hf g)
  have hf' := (f.isMaxFlow_iff_not_exists_augmentingPath hst).mp hf
  have hg' := (g.isMaxFlow_iff_not_exists_augmentingPath hst).mp hg
  exact Subset.antisymm
    (reachable_subset f (g.reachableCut_isCut hg')
      (h.trans (g.value_eq_cutCapacity_reachableCut hg')))
    (reachable_subset g (f.reachableCut_isCut hf')
      (h.symm.trans (f.value_eq_cutCapacity_reachableCut hf')))

/-- Width for a query with `s = n + m + b`, including the growth
caused by aggregation of capacities of parallel arcs. -/
def wordWidth (s : ℕ) := 3*(s+2)+4 + (3*s+s)

def stepBound (C s : ℕ) := C * (s+3)^5

theorem wordWidth_poly : Time.Poly wordWidth := by
  change Time.Poly (fun s => wordWidth s)
  unfold wordWidth
  repeat' first | exact Time.Poly.id | exact Time.Poly.const _ | apply Time.Poly.add |
    apply Time.Poly.mul

theorem stepBound_poly (C : ℕ) : Time.Poly (stepBound C) :=
  (Time.Poly.const C).mul ((Time.Poly.id.add (.const 3)).pow 5)

theorem fits_width {s : ℕ} (hk : k ≤ s+2) (hb : b ≤ 3*s+s) :
    Fits (wordWidth s) (ekWorkspace k) ∧
      Fits (wordWidth s) (ekBound k (2^b)) := by
  let A := 2^(s+2)
  have ha : 1 ≤ A := Nat.one_le_pow _ _ (by decide)
  have h₁ : k ≤ A := hk.trans Nat.lt_two_pow_self.le
  have h₂ := Nat.mul_le_mul h₁ h₁
  have h₃ := Nat.mul_le_mul h₂ h₁
  have h₄ := Nat.le_mul_of_pos_right A ha
  have h₅ := Nat.le_mul_of_pos_right (A*A) ha
  have he : 2^(3*(s+2)+4) = A*A*A*16 := by
    unfold A
    rw [pow_add,mul_comm 3,pow_mul,pow_succ,pow_two]
    rfl
  constructor
  · apply Fits.mono (w := 3*(s+2)+4) _ (Nat.le_add_right _ _)
    unfold Fits ekWorkspace
    rw [he]
    omega
  · apply Fits.mono (w := 3*(s+2)+4+b) _ (Nat.add_le_add_left hb _)
    unfold Fits ekBound
    rw [pow_add,he]
    have h : k*k*k+1+k*k+3 < A*A*A*16 := by omega
    apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_right h (show 0 < 2^b by positivity))
    rw [add_mul,add_mul]
    have hu := Nat.le_mul_of_pos_right (k*k*k+1) (show 0 < 2^b by positivity)
    omega

variable {R w N : ℕ}

def input (H : Data n m) := encodeFlowInput (dense H)

def outputSide (k : ℕ) (y : Cslib.WordRAM.Data R) : Finset (Fin k) :=
  univ.filter fun x => y.mem (ekCutAddr k x.val) < k

def readout (n m : ℕ) (y : Cslib.WordRAM.Data R) : Closure.Cut n m :=
  decode (outputSide (n+m+2) y)

theorem input_length (H : Data n m) : (input H).length = (n+m+2)^2+3 := by
  simp [input,encodeFlowInput,pow_two]

theorem input_fits {H : Data n m}
    (hw : ∀ i, (H i).2.2 ≤ 2^b) (hwidth : wordWidth (n+m+b) ≤ w) :
    InputFits w (input H) := by
  obtain ⟨h₁,h₂⟩ := fits_width (s := n+m+b) (k := n+m+2) (b := 3*n+3*m+b)
    (by omega) (by omega)
  have hs := h₁.mono hwidth
  unfold ekWorkspace at hs
  have hc := h₂.mono hwidth
  have hn : Fits w (n+m+2) := hs.of_le (by omega)
  refine ⟨hs.of_le (by rw [input_length,pow_two]; omega),fun z hz => ?_⟩
  simp only [input,encodeFlowInput,List.mem_cons] at hz
  rcases hz with rfl | rfl | rfl | hz
  · exact hn
  · exact hn.of_le (dense H).s.isLt.le
  · exact hn.of_le (dense H).t.isLt.le
  obtain ⟨u,v,rfl⟩ := mem_flattenMatrix_iff.mp hz
  exact hc.of_le ((dense_bound hw u v).trans (by unfold ekBound; omega))

/-- The final halt instruction is charged. Both the minimum value and
the vertex and edge masks must agree with the specified answer. -/
def Computes (prog : Program .exact R) (pc C w : ℕ) (H : Data n m) (D : Closure.Cut n m) : Prop :=
  InputFits w (input H) ∧
    ∃ (y : Cslib.WordRAM.Data R) (steps : ℕ),
      Runs w prog (State.init (input H)) ⟨pc,y⟩ steps ∧
      Cslib.WordRAM.step w prog ⟨pc,y⟩ = .halt (value H D) ∧
      steps+1 ≤ stepBound C (n+m) ∧ y.Bounded w ∧ readout n m y = D

/-- A single register count, program and time constant work for all queries. -/
structure UniformProgram where
  R : ℕ
  C : ℕ
  pc : ℕ
  positive : 0 < C
  prog : Program .exact R
  runs {n m b w : ℕ} (H : Data n m)
    (hw : ∀ i, (H i).2.2 ≤ 2^b) (hwidth : wordWidth (n+m+b) ≤ w) :
    Computes prog pc C w H (edmondsKarp.solve H)

/-- CSLib Frontier's uniform flat program computes exactly the same
source shore as the functional solver, for all labelled networks. -/
theorem uniform : Nonempty UniformProgram := by
  obtain ⟨R,C,pc,hC,prog,hprog⟩ := exists_edmondsKarp_program
  refine ⟨⟨R,C,pc,hC,prog,?_⟩⟩
  intro n m b w H hw hwidth
  obtain ⟨h₁,h₂⟩ := fits_width (s := n+m+b) (k := n+m+2) (b := 3*n+3*m+b)
    (by omega) (by omega)
  obtain ⟨y,steps,res,f,hrun,hhalt,hsteps,_,hf,hmin,hside,_,hres⟩ :=
    hprog (dense H) _ w (distinct H) (dense_bound hw) (h₁.mono hwidth) (h₂.mono hwidth)
  have he := edmondsKarpDense_correct (distinct H)
  have hread : readout n m y = edmondsKarp.solve H := by
    change decode (outputSide (n+m+2) y) = decode (edmondsKarpDense (dense H)).cut
    exact congrArg decode ((hside.trans (same_cut (distinct H) f _ hf he.1)).trans
      he.2.2.2.1.symm)
  have hi := input_fits hw hwidth
  refine ⟨hi,y,steps,hrun,?_,hsteps,hrun.bounded_init hi,hread⟩
  rw [← hread,readout,decode_value (H := H) (S := outputSide (n+m+2) y) hmin.1]
  exact hhalt.trans (congrArg Cslib.WordRAM.Outcome.halt hres)

theorem UniformProgram.page (U : UniformProgram) {P : Page m}
    (h : P.Good (routine edmondsKarp m) N b)
    {t D} (hd : (t,D) ∈ P.answers) :
    Computes U.prog U.pc U.C (wordWidth (N+m+capacityBits N m b)) (data P.G P.x t) D := by
  obtain ⟨hw,rfl,_⟩ := page_inputs edmondsKarp h t D hd
  exact U.runs _ hw (wordWidth_poly.mono (Nat.add_le_add_right
    (Nat.add_le_add_right h.1.1 _) _))

def querySize (s : ℕ) := s+s+capacityBits s s s

theorem querySize_poly : Time.Poly querySize := by
  change Time.Poly (fun s => querySize s)
  unfold querySize capacityBits
  repeat' first | exact Time.Poly.id | exact Time.Poly.const _ | apply Time.Poly.add |
    apply Time.Poly.mul

theorem querySize_le : N+m+capacityBits N m b ≤ querySize (N+m+b) := by
  unfold querySize capacityBits
  gcongr <;> omega

theorem pageWidth_poly : Time.Poly (fun s => wordWidth (querySize s)) :=
  wordWidth_poly.comp querySize_poly

/-- Sum the instruction allowances and the conversion costs over the
actual list of queries, retaining repetitions and the returned labels. -/
def UniformProgram.charge (U : UniformProgram) (P : Page m) (N b : ℕ) :=
  (P.answers.map fun a =>
    stepBound U.C (P.n+m) + work (data P.G P.x a.1) (capacityBits N m b)).sum

def pageBudget (C s : ℕ) := s^3 * (stepBound C (s+s) + budget (querySize s))

theorem pageBudget_poly (C : ℕ) : Time.Poly (pageBudget C) :=
  (Time.Poly.id.pow 3).mul (((stepBound_poly C).comp (.add .id .id)).add
    (budget_poly.comp querySize_poly))

theorem UniformProgram.charge_le (U : UniformProgram) {P : Page m}
    (h : P.Good (routine edmondsKarp m) N b) :
    U.charge P N b ≤ pageBudget U.C (N+m+b) := by
  let s := N+m+b
  have hn := h.1.1
  have hs : P.n+m ≤ s+s := by unfold s; omega
  have hq : P.n+m+capacityBits N m b ≤ querySize s :=
    le_trans (by omega) (querySize_le (N := N) (m := m) (b := b))
  unfold charge
  apply le_trans (List.sum_le_length_nsmul _ (stepBound U.C (s+s) + budget (querySize s)) ?_)
  · rw [List.length_map,h.2.2.1,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
  · intro i hi
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hi
    exact Nat.add_le_add ((stepBound_poly U.C).mono hs)
      ((work_le _ _).trans (budget_poly.mono hq))

def traceBudget (C s : ℕ) := 2*(s+1) * pageBudget C s

theorem traceBudget_poly (C : ℕ) : Time.Poly (traceBudget C) :=
  ((Time.Poly.const 2).mul (.add .id (.const 1))).mul (pageBudget_poly C)

/-- A common width works throughout the recursive decomposition.
Every recorded pair is the answer of the same program. The sum of
the allowances includes all calls in both children of each split. -/
theorem UniformProgram.trace (U : UniformProgram) {G : Graph n m} {x : Marginal.QVector m}
    (hn : 0 < n) (hx : Marginal.real x ∈ G.poly) (hb : Marginal.bits x ≤ b) :
    let pages := ((routine edmondsKarp m).trace n G x).2
    let w := wordWidth (n+m+capacityBits n m b)
    w ≤ wordWidth (querySize (n+m+b)) ∧
    (pages.map fun P => U.charge P n b).sum ≤ traceBudget U.C (n+m+b) ∧
    ∀ P ∈ pages, ∀ t D, (t,D) ∈ P.answers →
      Computes U.prog U.pc U.C w (data P.G P.x t) D := by
  let L := routine edmondsKarp m
  have h := L.traced (built L hn hx hb)
  refine ⟨wordWidth_poly.mono querySize_le,?_,fun P hp _ _ hd => U.page (h.good P hp) hd⟩
  refine le_trans (List.sum_le_length_nsmul _ (pageBudget U.C (n+m+b)) ?_) ?_
  · intro i hi
    obtain ⟨P,hp,rfl⟩ := List.mem_map.mp hi
    exact U.charge_le (h.good P hp)
  · rw [List.length_map,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (h.pages.trans (by omega))

end ThinTrees.CostLP.IntegerCut.EK
