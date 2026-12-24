module

public import ThinTrees.SigningTimeInitial

@[expose] public section

/-! # From the quantified auxiliary form to the face routine

The caller supplies a product construction, the external optimizers,
and an auxiliary-form proposal function. No choice is needed inside
the packing, signing, or stopping algorithms. All complexity statements
are in terms of the indicated oracle calls and rational input sizes.
-/

noncomputable section
namespace ThinTrees.FaceAlgorithm
open Marginal PrizeAlgorithm MoveSearch

variable {n m K : ℕ} {A : ℝ} {G : Graph (n+1) m}
  {width queries : ℕ → ℕ} {z : QVector m}

/-- The initial rank minimizations have at most m elements. The number
of copies of any one edge is bounded by the total of 2mn. -/
structure Procedures (G : Graph (n+1) m) (width queries : ℕ → ℕ) where
  product : ∀ z, real z ∈ G.poly → Product G (real z)
  initial : ∀ z hz, Initial.Solvers (product z hz) (queries (n+m))
  tools : ∀ z, real z ∈ G.poly → Tools G (real z) queries
  picker : ∀ z, real z ∈ G.poly → Picker G (real z) width

/-- A polynomial bound as a function of the input length. The first
summand counts copy generation, initial packing, and gluing. -/
def faceBound (width queries : ℕ → ℕ) (N : ℕ) :=
  Initial.bound N N (queries N) + N*perStep width queries N

theorem faceBound_poly (hw : Time.Poly width) (hj : Time.Poly queries) :
    Time.Poly (faceBound width queries) := by
  apply Time.Poly.add _ (Time.Poly.id.mul (perStep_poly hw hj))
  simp only [Initial.bound]
  repeat' first | exact Time.Poly.id | exact Time.Poly.const _ | exact hj |
    apply Time.Poly.add | apply Time.Poly.mul

namespace Procedures
variable (D : Procedures G width queries)

def Ready (K : ℕ) (A : ℝ) := ∀ z hz, (D.picker z hz).Ready queries K A

def input (hz : real z ∈ G.poly) : Input G z :=
  ⟨D.product z hz,Initial.pack _ (D.initial z hz) hz (D.tools z hz).ok,
    (D.picker z hz).attempt (D.tools z hz)⟩

theorem valid (ha : 0 ≤ A) (hd : D.Ready K A) (hz : real z ∈ G.poly) :
    (D.input hz).Valid K A :=
  ⟨Initial.used _ (D.initial z hz) hz (D.tools z hz).ok,
    (D.picker z hz).succeeds (D.tools z hz) ha (hd z hz)⟩

/-- This function has a proof of input validity, as is available in
the reduction whenever the face routine is called. -/
def evaluate (hz : real z ∈ G.poly) : Label m × List ℕ :=
  if hm : 0 < m then
    let log := (D.picker z hz).execute (D.tools z hz) (Nat.log 2 m) m hm (D.input hz).initial
    (log.1.val,log.2)
  else (∅,[])

theorem evaluate_eq (hz : real z ∈ G.poly) :
    (D.evaluate hz).1 = (D.input hz).run := by
  unfold evaluate Input.run
  split
  · simp only [Picker.execute_eq]
    rfl
  rfl

def charged (hz : real z ∈ G.poly) :=
  Initial.calls _ (D.initial z hz) (D.tools z hz).test + (D.evaluate hz).2.sum

lemma counted (hw : Time.Poly width) (hj : Time.Poly queries) (hz : real z ∈ G.poly) :
    (D.evaluate hz).2.length ≤ Nat.log 2 m ∧
    D.charged hz ≤ faceBound width queries (n+1+m+Marginal.bits z) := by
  have h : (D.evaluate hz).2.length ≤ Nat.log 2 m ∧
      (D.evaluate hz).2.sum ≤ Nat.log 2 m * perStep width queries (n+m) := by
    unfold evaluate
    split
    · rename_i hm
      exact (D.picker z hz).charges (D.tools z hz) hw hj _ hm le_rfl _
    simp
  refine ⟨h.1, Nat.add_le_add ((Initial.charges _ (D.initial z hz) hz _).trans ?_)
    (h.2.trans (Nat.mul_le_mul ((Nat.log_le_self _ _).trans (by omega))
      ((perStep_poly hw hj).mono (by omega))))⟩
  have hq := hj.mono (show n+m ≤ n+1+m+Marginal.bits z by omega)
  unfold Initial.bound
  gcongr <;> omega

theorem correct (hK : 1 ≤ K) (ha : 0 ≤ A) (hd : D.Ready K A) (hz : real z ∈ G.poly) :
    Fintype.card (D.product z hz).InitialRecord ≤ 2*m*n ∧
    (D.evaluate hz).1 ∈ G.faceBases (real z) ∧
      G.Thin (FaceAlgorithm.constant K A) (real z) (D.evaluate hz).1 := by
  rw [D.evaluate_eq hz]
  exact (D.valid ha hd hz).correct hz hK ha

/-- Total extension for the LP interface. On valid inputs its output
is exactly evaluate; the validity decision can be supplied externally. -/
def routine (validInput : DecidablePred (fun z => real z ∈ G.poly))
    (hK : 1 ≤ K) (ha : 0 ≤ A) (hd : D.Ready K A) :
    FaceRoutine G (FaceAlgorithm.constant K A) where
  run z :=
    letI := validInput z
    if hz : real z ∈ G.poly then (D.evaluate hz).1 else ∅
  spec z hz := by
    rw [dite_eq_left hz]
    exact (D.correct hK ha hd hz).2

theorem routine_eq (validInput : DecidablePred (fun z => real z ∈ G.poly))
    (hK : 1 ≤ K) (ha : 0 ≤ A) (hd : D.Ready K A) (hz : real z ∈ G.poly) :
    (D.routine validInput hK ha hd).run z = (D.evaluate hz).1 := by
  simp [routine,hz]

theorem execution (hw : Time.Poly width) (hj : Time.Poly queries)
    (validInput : DecidablePred (fun z => real z ∈ G.poly))
    (hK : 1 ≤ K) (ha : 0 ≤ A) (hd : D.Ready K A) (hz : real z ∈ G.poly) :
    let F := D.routine validInput hK ha hd
    F.run z = (D.evaluate hz).1 ∧ F.run z ∈ G.faceBases (real z) ∧
    G.Thin (FaceAlgorithm.constant K A) (real z) (F.run z) ∧
    Fintype.card (D.product z hz).InitialRecord ≤ 2*m*n ∧
    (D.evaluate hz).2.length ≤ Nat.log 2 m ∧
    D.charged hz ≤ faceBound width queries (n+1+m+Marginal.bits z) := by
  obtain ⟨hc,hf,ht⟩ := D.correct hK ha hd hz
  dsimp only
  rw [D.routine_eq validInput hK ha hd hz]
  exact ⟨rfl,hf,ht,hc,D.counted hw hj hz⟩

end Procedures
end ThinTrees.FaceAlgorithm
