module

public import ThinTrees.RuntimeReduction
public import ThinTrees.RuntimeSigningTrace

@[expose] public section

/-! # Connecting the Section 1 machines to the existing rounding proofs

The two lists returned by the component functions are the masks from
the face procedure and the half-prize search, with the product oracle
at the capped primal point. The equalities below are independent of
any eventual machine bounds for the two component functions. -/

namespace ThinTrees.Runtime.Reduction
open Marginal PrizeAlgorithm RuntimeMarginal TightSearch
open Turing.MultiTapeTM

abbrev Body := ∀ n m, Graph (n+1) m → QVector m → QVector m → Label m

def readVec (m : ℕ) (v : List ℚ) : QVector m := fun i => v.getD i.val 0

def readGraph (n m : ℕ) (l : List (ℕ × ℕ)) : Graph (n+1) m :=
  ⟨fun i => ⟨min n (l.getD i.val (0,0)).1,Nat.lt_succ_of_le (min_le_left _ _)⟩,
   fun i => ⟨min n (l.getD i.val (0,0)).2,Nat.lt_succ_of_le (min_le_left _ _)⟩⟩

def unpack (f : Body) (a : SignedInput) : List Bool :=
  let n := a.1.1.1 - 1
  let m := a.1.1.2.length
  maskOf (f n m (readGraph n m a.1.1.2) (readVec m a.1.2) (readVec m a.2))

variable {n m : ℕ}

lemma read_vec (v : QVector m) : readVec m (List.ofFn v) = v :=
  funext fun i => lookup v 0 i

lemma read_graph (G : Graph (n+1) m) : readGraph n m (graph G).2 = G := by
  have edge (v : Fin (n+1)) : (⟨min n v.val,Nat.lt_succ_of_le (min_le_left _ _)⟩ : Fin (n+1)) = v :=
    Fin.ext (min_eq_right (Nat.le_of_lt_succ v.isLt))
  cases G with
  | mk src dst =>
    simp only [readGraph,graph,lookup,edge]

lemma unpack_eq (f : Body) (G : Graph (n+1) m) (z p : QVector m) :
    unpack f (point G z,List.ofFn p) = maskOf (f n m G z p) := by
  have he : (graph G).2.length = m := List.length_ofFn
  have hn : (graph G).1 - 1 = n := rfl
  simp only [unpack,point]
  rw [hn,he,read_graph,read_vec,read_vec]

/-- The same face procedure at every use, including the tree walk
that orders pairs for the half-prize search. -/
structure Components (Cf : ℝ) (Λ : ℕ) where
  half : ∀ m, Half m Λ
  tree : ∀ n m (G : Graph (n+1) m), FaceRoutine G Cf

namespace Components
variable {Cf : ℝ} {Λ : ℕ} (D : Components Cf Λ) (U : CostLP.IntegerCut.EK.UniformProgram)

def face (q : Point) := unpack (fun n m G x _ => (D.tree n m G).run x) (q,q.2)

def prize := unpack fun n m G z p =>
  ((D.half m).solve (D.tree n m G) z z p (1/2)).run
    (fun S => independent U (point G z,maskOf S))

theorem face_spec : FaceCorrect Cf D.face := by
  intro n m hn G z hz
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨ht,hc⟩ := (D.tree n m G).spec _ hz
    exact ⟨_,ht,unpack_eq _ G z z,hc⟩

theorem prize_spec (hcf : 0 < Cf) (hΛ : 1 ≤ Λ) :
    PrizeCorrect (constant Cf Λ / (1/2)^20) (D.prize U) := by
  intro n m hn G z p hz hp
  cases n with
  | zero => omega
  | succ n =>
    have hT := ((D.tree n m G).spec z hz).1
    have hpos (i) : 0 ≤ real p i := by simpa [real] using hp i
    have hi := independent_iff U G z hn hz
    obtain ⟨_,hI,hp',ht⟩ := (D.half m).solve_spec (D.tree n m G) hn hcf hΛ hz
      (η := 1/2) hi ⟨_,hT⟩ (G.face_exchange _) (G.nonneg hz) (fun _ => le_rfl)
      (G.face_independent hz) hpos (by norm_num) (by norm_num)
    refine ⟨_,hI,unpack_eq _ G z p,?_,?_⟩
    · norm_num at hp'
      linarith only [hp']
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using ht

variable (P : DenseLP.Machine)

def round := signed P U D.face (D.prize U)

def weights := distribution P (D.round U P)

theorem outputs (hcf : 0 < Cf) (hΛ : 1 ≤ Λ) :
    SignedCorrect (combined Cf Λ) (D.round U P) ∧
    MarginalCorrect (combined Cf Λ) (D.weights U P) := by
  have hk : 0 ≤ Cf + constant Cf Λ / (1/2)^20 := by
    have := constant_pos hcf Λ
    positivity
  have h : SignedCorrect (combined Cf Λ) (D.round U P) :=
    signed_spec P U D.face_spec (D.prize_spec U hcf hΛ) hk
  refine ⟨h,?_⟩
  intro n m hn G x hx
  obtain ⟨_,hr,he⟩ := h hn G x hx
  exact distribution_spec P hr he

/-- Only the two runtime obligations remain in the reduction. The
correctness proofs above already use the prescribed component outputs. -/
theorem times (hf : RunsInPolyTime encPoint encBits D.face)
    (hp : RunsInPolyTime encSignedInput encBits (D.prize U)) :
    RunsInPolyTime encSignedInput encBits (D.round U P) ∧
    RunsInPolyTime encPoint encOutput (D.weights U P) := by
  have ht := signed_time P U hf hp
  exact ⟨ht,runs_iff.mpr (distribution_time P (runs_iff.mp ht))⟩

end Components
end ThinTrees.Runtime.Reduction
