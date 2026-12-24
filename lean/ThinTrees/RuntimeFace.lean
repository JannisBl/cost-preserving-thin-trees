module

public import ThinTrees.RuntimeFaceController
public import ThinTrees.RuntimeBridge

@[expose] public section

/-! # Identifying the binary face controller with the guarded algorithm

The open implementation input is the proposal generator. Its output
must be the actual auxiliary data or failure of the algorithm's picker
on the current packing. All subsequent signing, transfer optimization,
gluing and stopping operations have fixed machines.
-/

namespace ThinTrees.Runtime.Face
open Turing.MultiTapeTM Marginal FaceAlgorithm Discrepancy CostLP.IntegerCut
open CostLP.IntegerCut.EK

variable (U : UniformProgram) (S : PolySigning) (R : OptimizationRoutines) (gen : Generator)

/-- Select the implementation of graphic packing by rank-preserving transfers. -/
def NoPartition (R : OptimizationRoutines) : Prop :=
  ∀ N d r c hd hr hc, R.partition N d r c hd hr hc = none

noncomputable def encode {n m t : ℕ} {G : Graph (n+1) m} {z : QVector m}
    {T : Pack G (real z) t} (C : Candidate T Refined.width) : Repacking.Request :=
  Repacking.request Fintype.equivFin C.control C.ht C.hb

def Generates (R : OptimizationRoutines) (S : PolySigning) (gen : Generator) : Prop :=
  ∀ {n m : ℕ} (G : Graph (n+1) m) (z : QVector m) (hz : real z ∈ G.poly)
    (t : ℕ) (T : Pack G (real z) t),
    gen (point G z,trees T) =
      ((R.procedures S.matrixSigning G).picker z hz t T).map encode

variable {n m t : ℕ} {G : Graph (n+1) m} {z : QVector m}

noncomputable abbrev routines (G : Graph (n+1) m) :=
  guardedFace edmondsKarp (R.helpers S.matrixSigning) R.deletion G

lemma procedures_eq (hc : R.cuts = edmondsKarp) :
    R.procedures S.matrixSigning G = routines S R G := by
  rw [OptimizationRoutines.procedures,hc]

lemma initial_eq (hn : NoPartition R) (hz : real z ∈ G.poly) :
    InitialPacking.run U (point G z) = trees (((routines S R G).input hz).initial) := by
  let P := InitialPacking.prepared G z hz
  let o := initialSolvers (R.helpers S.matrixSigning) P
  have ho : ∀ i, (o i).partition = none := fun _ => hn _ _ _ _ _ _ _
  exact InitialPacking.run_eq U hz o ho

lemma candidate_eq (hn : NoPartition R) (hz : real z ∈ G.poly) {T : Pack G (real z) t}
    (C : Candidate T Refined.width) :
    Repacking.signed U S (encode C) =
      trees (C.result ((routines S R G).tools z hz)).pack := by
  let o := C.solvers ((routines S R G).tools z hz)
  have ho : ∀ i, (o i).partition = none := fun _ => hn _ _ _ _ _ _ _
  exact Repacking.signed_eq U S Fintype.equivFin C.control C.ht C.hb o ho hz

lemma proposal_eq (hc : R.cuts = edmondsKarp) (hn : NoPartition R) (hg : Generates R S gen)
    (hz : real z ∈ G.poly) (t : ℕ) (T : Pack G (real z) t) :
    propose U S gen (point G z) (trees T) =
      (((routines S R G).input hz).step t T).elim [] (fun A => trees A.pack) := by
  rw [propose,hg G z hz t T,procedures_eq S R hc]
  change _ = (((routines S R G).picker z hz).attempt ((routines S R G).tools z hz) t T).elim
    [] (fun A => trees A.pack)
  unfold Picker.attempt
  cases (routines S R G).picker z hz t T with
  | none => rfl
  | some C => exact candidate_eq U S R hn hz C

theorem evaluate_eq (hc : R.cuts = edmondsKarp) (hn : NoPartition R) (hg : Generates R S gen)
    (hz : real z ∈ G.poly) :
    run U S gen (point G z) = maskOf (((R.procedures S.matrixSigning G).evaluate hz).1) := by
  rw [procedures_eq S R hc,Procedures.evaluate_eq,FaceAlgorithm.Input.run,run]
  have hm : (point G z).2.length = m := List.length_ofFn
  rw [hm]
  split
  · rename_i h
    rw [initial_eq U S R hn hz]
    exact loop_eq U S gen _ (proposal_eq U S R gen hc hn hg hz) _ _ h _
  rename_i h
  obtain rfl : m = 0 := by omega
  rw [initial_eq U S R hn hz]
  simp [trees,maskOf]

variable {Cf : ℝ} {Λ : ℕ}

/-- A polynomial generator suffices for a uniform face machine agreeing
with the given Section 1 component on every feasible input. -/
theorem controller (D : Reduction.Components Cf Λ)
    (hc : R.cuts = edmondsKarp) (hn : NoPartition R)
    (ht : ∀ {n m} (G : Graph (n+1) m) (x : QVector m) (hx : real x ∈ G.poly),
      (D.tree n m G).run x = ((R.procedures S.matrixSigning G).evaluate hx).1)
    (hf : Fast gen) (hg : Generates R S gen) :
    RunsInPolyTime encPoint encBits (run U S gen) ∧
    ∀ {n m} (G : Graph (n+1) m) (x : QVector m), real x ∈ G.poly →
      run U S gen (point G x) = D.face (point G x) := by
  refine ⟨run_time U S gen hf,?_⟩
  intro n m G x hx
  rw [evaluate_eq U S R gen hc hn hg hx,← ht G x hx]
  exact (Reduction.unpack_eq (fun n m G z _ => (D.tree n m G).run z) G x x).symm

theorem controller_correct (D : Reduction.Components Cf Λ)
    (hc : R.cuts = edmondsKarp) (hn : NoPartition R)
    (ht : ∀ {n m} (G : Graph (n+1) m) (x : QVector m) (hx : real x ∈ G.poly),
      (D.tree n m G).run x = ((R.procedures S.matrixSigning G).evaluate hx).1)
    (hf : Fast gen) (hg : Generates R S gen) :
    RunsInPolyTime encPoint encBits (run U S gen) ∧ Reduction.FaceCorrect Cf (run U S gen) := by
  obtain ⟨h,he⟩ := controller U S R gen D hc hn ht hf hg
  refine ⟨h,?_⟩
  intro n m hn G z hz
  cases n with
  | zero => omega
  | succ n =>
    rw [he G z hz]
    exact D.face_spec hn G z hz

end ThinTrees.Runtime.Face
