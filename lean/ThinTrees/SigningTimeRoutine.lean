module

public import ThinTrees.SigningTimeFace
public import ThinTrees.CostSearch

@[expose] public section

/-! # The face algorithm with supplied numerical and combinatorial routines

The auxiliary picker is the only construction specific to the form.
The two generic solver families accept rational rank-one input and
bounded integer submodular objectives, respectively. The face test
uses the same tight-set construction as the signed-cost algorithm.
-/

noncomputable section
namespace ThinTrees.FaceAlgorithm
open Marginal PrizeAlgorithm MoveSearch Discrepancy PackingAlgorithm

variable {n m K : ℕ} {A : ℝ} {G : Graph (n+1) m}
  {width queries : ℕ → ℕ} {z : QVector m}

/-- Required range of integer minimizers. Here d counts labels, r counts
trees, and c bounds each individual capacity. -/
def RankInput (queries : ℕ → ℕ) : Prop :=
  ∀ N d r c : ℕ, d ≤ N*N → r ≤ N → c ≤ 2*N*N+1 → Nonempty (Optimizer d r c (queries N))

structure Solvers (queries : ℕ → ℕ) where
  sign : ∀ (E D : Type) [Fintype E] [Fintype D], Signer E D
  rank : ∀ N d r c : ℕ, d ≤ N*N → r ≤ N → c ≤ 2*N*N+1 → Optimizer d r c (queries N)

/-- Existence only. A user of the conditional algorithm supplies actual
solver functions rather than calling this lemma inside the procedure. -/
lemma solvers_exist (ej : EJ) (iff : RankInput queries) : Nonempty (Solvers queries) :=
  ⟨⟨fun _ _ => Classical.choice (signer_exists ej),
    fun N d r c hd hr hc => Classical.choice (iff N d r c hd hr hc)⟩⟩

abbrev Products (G : Graph (n+1) m) := ∀ z, real z ∈ G.poly → Product G (real z)
abbrev Proposals (G : Graph (n+1) m) (width : ℕ → ℕ) :=
  ∀ z, real z ∈ G.poly → Picker G (real z) width

variable (S : Solvers queries) (L : CostLP.CutRoutine m) (R : Products G)
  (P : Proposals G width)

def initialSolvers (V : Product G (real z)) : Initial.Solvers V (queries (n+m)) :=
  fun i => S.rank (n+m) _ _ _ (by
    refine (Initial.ne_le V i).trans ?_
    have h : m ≤ n+m := by omega
    exact h.trans (Nat.le_mul_self _)) (by omega) (by nlinarith)

def toolsFor (hz : real z ∈ G.poly) : Tools G (real z) queries where
  sign := S.sign
  minimize t d hd := S.rank (n+m+t) d t 1
    (hd.trans (Nat.mul_le_mul (by omega) (by omega))) (by omega) (by omega)
  test := (L.build (n+1) G z).1.test Finset.univ
  ok := Bundle.test_correct hz (L.build_spec (n+1) (by omega) le_rfl hz).1

def Procedures.from_prep : Procedures G width queries where
  product := R
  initial z hz := initialSolvers S (R z hz)
  tools _ hz := toolsFor S L hz
  picker := P

/-- The conditional statement, for a caller's proposal function. -/
theorem face_execution (hw : Time.Poly width) (hj : Time.Poly queries)
    (validInput : DecidablePred (fun z => real z ∈ G.poly))
    (hK : 1 ≤ K) (ha : 0 ≤ A)
    (hp : ∀ z hz, (P z hz).Ready queries K A) :
    let D := Procedures.from_prep S L R P
    let F := D.routine validInput hK ha hp
    ∀ z (hz : real z ∈ G.poly),
    F.run z = (D.evaluate hz).1 ∧ F.run z ∈ G.faceBases (real z) ∧
    G.Thin (FaceAlgorithm.constant K A) (real z) (F.run z) ∧
    Fintype.card (R z hz).InitialRecord ≤ 2*m*n ∧
    (D.evaluate hz).2.length ≤ Nat.log 2 m ∧
    D.charged hz ≤ faceBound width queries (n+1+m+Marginal.bits z) :=
  fun _ hz => (Procedures.from_prep S L R P).execution hw hj validInput hK ha hp hz

/-- Obtain proposal functions from the static sized form statement. This
uses choice only to supply the missing proposal implementation. -/
theorem proposals_exist (hw : Time.Poly width) (hj : Time.Poly queries)
    (hf : SizedAuxiliary width) :
    ∃ K A, 1 ≤ K ∧ 0 ≤ A ∧ ∀ {n m : ℕ} (G : Graph (n+1) m),
      ∃ P : Proposals G width, ∀ z hz, (P z hz).Ready queries K A := by
  obtain ⟨K,A,hK,ha,h⟩ := picker_exists (sized_repack hw hj hf).2
  refine ⟨K,A,hK,ha,?_⟩
  intro n m G
  choose P hp using fun z (hz : real z ∈ G.poly) => h G _ hz
  exact ⟨P,hp⟩

/-- A single pair of constants works simultaneously for every graph,
product builder and both oracle families. The existential proposal
function is passed into the conditional algorithm above. -/
theorem routine_of_sized (hw : Time.Poly width) (hj : Time.Poly queries)
    (hf : SizedAuxiliary width) :
    Time.Poly (faceBound width queries) ∧
    ∃ K A, 1 ≤ K ∧ 0 ≤ A ∧ 0 < FaceAlgorithm.constant K A ∧
    ∀ {n m : ℕ} (G : Graph (n+1) m), ∃ P : Proposals G width,
    ∀ (S : Solvers queries) (L : CostLP.CutRoutine m) (R : Products G)
      (_validInput : DecidablePred (fun z => real z ∈ G.poly)),
    ∃ F : FaceRoutine G (FaceAlgorithm.constant K A),
    let D := Procedures.from_prep S L R P
    ∀ z (hz : real z ∈ G.poly),
    F.run z = (D.evaluate hz).1 ∧ F.run z ∈ G.faceBases (real z) ∧
    G.Thin (FaceAlgorithm.constant K A) (real z) (F.run z) ∧
    Fintype.card (R z hz).InitialRecord ≤ 2*m*n ∧
    (D.evaluate hz).2.length ≤ Nat.log 2 m ∧
    D.charged hz ≤ faceBound width queries (n+1+m+Marginal.bits z) := by
  obtain ⟨K,A,hK,ha,h⟩ := proposals_exist hw hj hf
  refine ⟨faceBound_poly hw hj,K,A,hK,ha,FaceAlgorithm.constant_pos hK A,?_⟩
  intro n m G
  obtain ⟨P,hP⟩ := h G
  exact ⟨P,fun S L R validInput =>
    ⟨_,face_execution S L R P hw hj validInput hK ha hP⟩⟩

end ThinTrees.FaceAlgorithm
