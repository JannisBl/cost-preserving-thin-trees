module

public import ThinTrees.SigningTimeSized
public import ThinTrees.FaceRoutine

@[expose] public section

/-! # A certified attempt with no cutoff parameter

A proposed matrix need not meet the asymptotic guarantee on a small
instance. We still carry out the search and glue only trees certified by
the face test. These use a subset of the input capacities. The caller
tests the computed sizes, retaining the old list on failure.
-/

noncomputable section
namespace ThinTrees.FaceAlgorithm
open Discrepancy MoveSearch Frame.Elimination

variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m}
  {width queries : ℕ → ℕ} {T : Pack G x t}

/-- The data that a successful construction of the auxiliary form passes
to the rest of the algorithm. There is deliberately no lower bound on b
involving an unknown real constant. -/
structure Candidate (T : Pack G x t) (width : ℕ → ℕ) where
  b : ℕ
  hb : 1 ≤ b
  hbt : b ≤ t
  Q : Bundle T b
  hd : Q.q ≤ n
  L : Matrix (Fin n) (Fin n) ℚ
  height : Form.Height (width (n+t)) (castM L)
  control : Q.Controls (castM L)

structure Tools (G : Graph (n+1) m) (x : EdgeVec m) (queries : ℕ → ℕ) where
  sign : ∀ (E D : Type) [Fintype E] [Fintype D], Signer E D
  minimize : ∀ t d : ℕ, d ≤ m*t → PackingAlgorithm.Optimizer d t 1 (queries (n+m+t))
  test : Subsets m → Bool
  ok : Correct (G.faceBases x) test

namespace Candidate
variable (C : Candidate T width) (O : Tools G x queries)

theorem ht (C : Candidate T width) : 0 < t := C.hb.trans C.hbt

def solvers : C.Q.Solvers (queries (n+m+t)) :=
  fun i => O.minimize t _ (C.Q.quotient_le i)

def plus := Bundle.chosen C.control C.ht C.hb (O.sign _ _)
def size := C.Q.largest (C.solvers O) (C.plus O)
def output (j : Fin (C.size O)) :=
  (Bundle.repackPlan C.control C.ht C.hb (O.sign _ _) (C.solvers O) j).run O.test

theorem fits : C.size O ≤ t ∧ C.Q.Supports (C.plus O) (C.size O) := by
  have h0 : C.Q.Supports (C.plus O) 0 := by intro i k p hs; simp
  obtain ⟨_,hu,hs⟩ := C.Q.largest_spec (C.solvers O) (C.plus O) C.hb (Nat.zero_le _) h0
  exact ⟨hu.trans (Nat.div_le_self _ _),hs⟩

theorem assembled :
    ∃ U : Pack G x (C.size O), (∀ j, (U j).val = C.output O j) ∧
      ∀ s, U.load s ≤ T.load s := by
  obtain ⟨hr,hs⟩ := C.fits O
  have hv := (C.Q.trees_spec (C.solvers O) (C.plus O) C.hb hr hs).1
  obtain ⟨U,hu,hl⟩ := C.Q.assemble_spec (C.solvers O) (C.plus O) O.ok hv
  refine ⟨U,hu,fun s => (hl s).trans ?_⟩
  have hw (e) : 0 ≤ Bundle.cutWeight G s e := by
    simp [Bundle.cutWeight,incidence]; split <;> simp
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun e _ _ => hw (C.Q.label e))).trans ((C.Q.subset _ hw).trans ?_)
  simp [Bundle.cutWeight,incidence,Pack.load]

/-- The two projections of output are computed by the common size search
and the greedy face plans. No witness-selection function enters the data. -/
def trees : Pack G x (C.size O) := fun j => ⟨C.output O j,by
  obtain ⟨U,hu,_⟩ := C.assembled O
  rw [← hu j]; exact (U j).property⟩

lemma trees_eq {U : Pack G x (C.size O)} (hu : ∀ j, (U j).val = C.output O j) :
    C.trees O = U := funext fun j => Subtype.ext (hu j).symm

def result : Pack.Subpacking T :=
  ⟨C.size O,C.trees O,by
    obtain ⟨U,hu,hl⟩ := C.assembled O
    rw [C.trees_eq O hu]; exact hl⟩

def calls := C.Q.operations (C.solvers O) (C.plus O) (C.size O) O.test

theorem charged (hw : Time.Poly width) :
    C.calls O ≤ repackBound width queries (n+m+t) ∧
    C.Q.SmallInputs (Bundle.request C.control C.ht C.hb) (repackBound width queries (n+m+t)) := by
  let N := n+m+t + width (n+m+t) + queries (n+m+t)
  have hn : n ≤ N := by unfold N; omega
  have hm : m ≤ N := by unfold N; omega
  have ht : t ≤ N := by unfold N; omega
  have hk : width (n+t) ≤ N :=
    le_trans (hw.mono (by omega : n+t ≤ n+m+t)) (by unfold N; omega)
  have hq : queries (n+m+t) ≤ N := by unfold N; omega
  obtain ⟨hr,hs⟩ := C.fits O
  have hc := (C.Q.trees_spec (C.solvers O) (C.plus O) C.hb hr hs).2
  exact ⟨(C.Q.operations_le (C.solvers O) (C.plus O) O.test C.hb hr
    (Nat.add_le_add (C.Q.scanCost_le (C.solvers O) (C.plus O) C.hb) hc)).trans
    (Bundle.op_bound hn hm ht (C.hbt.trans ht) (C.hd.trans hn) hq),
    Bundle.small_inputs C.control C.ht C.hb C.height
      (Bundle.bit_bound hn hm ht (C.hbt.trans ht) hk)⟩

def Good (queries : ℕ → ℕ) (A : ℝ) :=
  A*rate t ≤ 1/4 ∧ ∀ O : Tools G x queries,
    Bundle.BoundedStep C.control C.ht C.hb (O.sign _ _) (C.solvers O) O.test
      (repackBound width queries (n+m+t)) (A*rate t)

theorem performance {A : ℝ} (h : C.Good queries A) :
    0 < (C.result O).r ∧ 2*(C.result O).r ≤ t ∧
    (1/2-A*rate t)*t ≤ (C.result O).r ∧
    ∀ s, (C.result O).pack.load s ≤ (1/2+A*rate t)*T.load s := by
  obtain ⟨_,_,hr,hu,hl,U,hU,hcut⟩ := h.2 O
  refine ⟨hr,hu,hl,?_⟩
  change ∀ s, (C.trees O).load s ≤ _
  rw [C.trees_eq O hU]
  exact hcut

end Candidate

abbrev Picker (G : Graph (n+1) m) (x : EdgeVec m) (width : ℕ → ℕ) :=
  ∀ t (T : Pack G x t), Option (Candidate T width)

namespace Picker
variable (P : Picker G x width) (O : Tools G x queries)

def Ready (queries : ℕ → ℕ) (K : ℕ) (A : ℝ) :=
  ∀ t, K < t → ∀ T : Pack G x t, ∃ C, P t T = some C ∧ C.Good queries A

def attempt : Pack.Attempt G x := fun t T => (P t T).map fun C => C.result O

theorem succeeds {A : ℝ} {K : ℕ} (ha : 0 ≤ A) (h : P.Ready queries K A) :
    Pack.SucceedsAbove (P.attempt O) K A := by
  intro t ht T
  obtain ⟨C,hc,hg⟩ := h t ht T
  obtain ⟨hr,hu,hl,hcut⟩ := C.performance O hg
  exact ⟨C.result O,by simp [attempt,hc],A*rate t,hr,hu,
    mul_nonneg ha (rate_nonneg t),hg.1,le_rfl,hl,hcut⟩

end Picker

/-- Nonconstructive availability of the candidate interface. An efficient
implementation must instead supply its own picker and prove Ready. -/
theorem picker_exists (h : SizedRepacking width queries) :
    ∃ K A, 1 ≤ K ∧ 0 ≤ A ∧ ∀ {n m : ℕ} (G : Graph (n+1) m) (x : EdgeVec m), x ∈ G.poly →
    ∃ P : Picker G x width, P.Ready queries K A := by
  classical
  obtain ⟨K,A,hK,hA,hs⟩ := h
  refine ⟨K,A,hK,hA,?_⟩
  intro n m G x hx
  let feasible (t) (T : Pack G x t) := ∃ C : Candidate T width, C.Good queries A
  let P : Picker G x width := fun t T => if h : feasible t T then some h.choose else none
  refine ⟨P,fun t ht T => ?_⟩
  obtain ⟨b,Q,L,hc,ht',hb,hbt,hd,hL,hsmall,hp⟩ := hs G x hx t ht T
  have hgood : feasible t T :=
    ⟨⟨b,hb,hbt,Q,hd,L,hL,hc⟩,hsmall,fun O =>
      hp (O.sign _ _) (fun i => O.minimize t _ (Q.quotient_le i)) le_rfl _ O.ok⟩
  exact ⟨hgood.choose,by simp [P,hgood],hgood.choose_spec⟩

end ThinTrees.FaceAlgorithm
