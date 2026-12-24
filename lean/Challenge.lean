module

public import Mathlib
public import Cslib.Computability.Encoding.Basic
public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic

/-!
# Cost-preserving globally thin spanning trees and exact edge marginals

The last four declarations state the main results of Section 1. Their holes
are intentional. Compare them with the proved declarations in Statements.lean
via Solution.lean. This file imports only Mathlib and CSLib.

The machine model is CSLib's deterministic multitape model. The extra encodings
below are adapted from CSLib Frontier (commit 5e816ba8342765c4069008e6625e332419e23779,
Encodings/{IntBinary,Rat,Unary,Option}.lean). Copyright 2026 Christian Reitwiessner
and Samuel Schlesinger. Apache-2.0. Contributors include Karn Seth.
-/

@[expose] public section
open Cslib.Encoding Turing.MultiTapeTM

namespace Turing.MultiTapeTM
universe u
set_option backward.proofsInPublic true in
/-- Sign bit followed by the binary magnitude, least significant bit first. -/
def encIntBin : ℤ ↪ List Bool :=
  ⟨fun z => decide (z < 0) :: encNat z.natAbs, fun z w h => by
    simp only [List.cons.injEq, decide_eq_decide] at h
    have := encNat.injective h.2
    lia⟩
/-- A framed numerator followed by a binary denominator. -/
abbrev encRatData : ℤ × ℕ ↪ List Bool := encProd encIntBin encNat
/-- Encode a rational in reduced form. -/
def encRat : ℚ ↪ List Bool where
  toFun q := encRatData (q.num, q.den)
  inj' _ _ h :=
    Rat.ext (congrArg Prod.fst (encRatData.injective h))
      (congrArg Prod.snd (encRatData.injective h))
/-- One bit per unit of the reciprocal accuracy allowance in Theorem 1.4. -/
def encUnary : ℕ ↪ List Bool :=
  ⟨fun n => List.replicate n true, fun m n h => by simpa using congrArg List.length h⟩
/-- A query starts with a one bit. The empty string means that the machine halts. -/
def encSilentOption {α : Type u} (enc : α ↪ List Bool) : Option α ↪ List Bool :=
  ⟨fun o => o.elim [] (true :: enc ·), by rintro (_ | a) (_ | b) h <;> simp_all⟩
end Turing.MultiTapeTM

namespace ThinTrees
variable {n m : ℕ}

noncomputable section
/-! ## Graph, polytope and cut bounds -/
/-- Real vectors indexed by the labelled edges. -/
abbrev EdgeVec (m : ℕ) := Fin m → ℝ
/-- Each edge has a pair of endpoints. Parallel edges have distinct labels. -/
structure Graph (n m : ℕ) where
  src : Fin m → Fin n
  dst : Fin m → Fin n
/-- A two-colouring using both colours. -/
def NontrivialCut (s : Fin n → Bool) : Prop := ∃ i j, s i ≠ s j
/-- The two endpoints have different colours. -/
def Graph.Cross (G : Graph n m) (s : Fin n → Bool) (e : Fin m) : Prop :=
  s (G.src e) ≠ s (G.dst e)
/-- All edges crossing the cut. -/
def Graph.cut (G : Graph n m) (s : Fin n → Bool) : Finset (Fin m) :=
  Finset.univ.filter fun e => s (G.src e) ≠ s (G.dst e)
/-- Every nontrivial cut meets the selected edges. -/
def Graph.Connects (G : Graph n m) (T : Finset (Fin m)) : Prop :=
  ∀ s, NontrivialCut s → ∃ e ∈ T, G.Cross s e
/-- Inclusion-minimal connected spanning edge sets. -/
def Graph.trees (G : Graph n m) : Set (Finset (Fin m)) :=
  {T | G.Connects T ∧ ∀ e ∈ T, ∃ s, G.Cross s e ∧ ∀ f ∈ T, G.Cross s f → f = e}
/-- Edge indicator vector. -/
def incidence (T : Finset (Fin m)) : EdgeVec m :=
  fun e => if e ∈ T then 1 else 0
/-- Value of a signed linear objective. -/
def cost (c y : EdgeVec m) : ℝ := ∑ e, c e * y e
/-- The spanning tree polytope. -/
def Graph.poly (G : Graph n m) : Set (EdgeVec m) :=
  convexHull ℝ (incidence '' G.trees)
/-- A closed convex subset containing both endpoints of every open chord of Q that meets it. -/
structure ClosedFace (Q F : Set (EdgeVec m)) : Prop where
  sub : F ⊆ Q
  closed : IsClosed F
  convex : Convex ℝ F
  ends : ∀ ⦃u v : EdgeVec m⦄, u ∈ Q → v ∈ Q →
    ∀ ⦃a b : ℝ⦄, 0 < a → 0 < b → a + b = 1 →
      a • u + b • v ∈ F → u ∈ F ∧ v ∈ F
/-- Intersection of the faces containing x. All faces of this finite polytope are closed. -/
def Graph.face (G : Graph n m) (x : EdgeVec m) : Set (EdgeVec m) :=
  {y | y ∈ G.poly ∧ ∀ F, ClosedFace G.poly F → x ∈ F → y ∈ F}
/-- Each cut contains at most C times its fractional mass in selected edges. -/
def Graph.Thin (G : Graph n m) (C : ℝ) (x : EdgeVec m) (T : Finset (Fin m)) : Prop :=
  ∀ s, NontrivialCut s →
    (∑ e ∈ G.cut s, incidence T e) ≤ C * (∑ e ∈ G.cut s, x e)
/-- Incidences of thin trees in the minimal face. -/
def Graph.good (G : Graph n m) (C : ℝ) (x : EdgeVec m) : Set (EdgeVec m) :=
  {y | ∃ T ∈ G.trees, y = incidence T ∧ y ∈ G.face x ∧ G.Thin C x T}
/-- For every signed objective, some admissible tree costs at most the fractional point. -/
def CostRounding (G : Graph n m) (C : ℝ) (x : EdgeVec m) : Prop :=
  ∀ c : EdgeVec m, ∃ y ∈ G.good C x, cost c y ≤ cost c x
/-- All coordinates are rational. -/
def RationalPoint (x : EdgeVec m) : Prop :=
  ∀ e, ∃ q : ℚ, (q : ℝ) = x e
/-- A small support of admissible trees with positive rational weights and exact edge means. -/
def RationalMarginals (G : Graph n m) (C : ℝ) (x : EdgeVec m) : Prop :=
  ∃ (s : Finset (EdgeVec m)) (w : EdgeVec m → ℚ),
    s.card ≤ max 1 m ∧ (∀ y ∈ s, y ∈ G.good C x) ∧
    (∀ y ∈ s, 0 < w y) ∧ (∑ y ∈ s, w y) = 1 ∧
    (∀ e, ∑ y ∈ s, (w y : ℝ) * y e = x e)
/-- Spanning trees whose incidence vectors lie in the prescribed face. -/
def Graph.faceBases (G : Graph n m) (z : EdgeVec m) : Set (Finset (Fin m)) :=
  {T | T ∈ G.trees ∧ incidence T ∈ G.face z}
/-- Subsets of members of the basis family B. -/
def independentSets (B : Set (Finset (Fin m))) : Set (Finset (Fin m)) :=
  {I | ∃ T ∈ B, I ⊆ T}
/-- Convex hull of independent set indicators. -/
def independencePoly (B : Set (Finset (Fin m))) : Set (EdgeVec m) :=
  convexHull ℝ (incidence '' independentSets B)
/-- Basis exchange on the finite edge set. The basis family must also be nonempty. -/
def HasExchange {m : ℕ} (B : Set (Finset (Fin m))) : Prop :=
  ∀ A ∈ B, ∀ T ∈ B, ∀ e ∈ A, e ∉ T →
    ∃ f ∈ T, f ∉ A ∧ insert f (A.erase e) ∈ B
/-- Total fractional weight across a cut. -/
def mass (G : Graph n m) (s : Fin n → Bool) (y : EdgeVec m) : ℝ :=
  ∑ e ∈ G.cut s, y e
/-- Every nontrivial cut has weight at least one. -/
def Graph.UnitCuts (G : Graph n m) (x : EdgeVec m) : Prop :=
  ∀ s, NontrivialCut s → 1 ≤ mass G s x
end

namespace MoveSearch
/-- Edge subsets used in independence queries. -/
abbrev Subsets (m : ℕ) := Finset (Fin m)
/-- The oracle recognizes exactly the independent sets. -/
def Correct (B : Set (Subsets m)) (oracle : Subsets m → Bool) : Prop :=
  ∀ I, oracle I = true ↔ I ∈ independentSets B
end MoveSearch

/-! ## Rational inputs and outputs -/

namespace Marginal
/-- Rational vectors in edge order. -/
abbrev QVector (m : ℕ) := Fin m → ℚ
/-- An edge subset. -/
abbrev Label (m : ℕ) := Finset (Fin m)
/-- View a rational vector as a real vector. -/
def real (x : QVector m) : EdgeVec m := fun e => x e
/-- For each cost vector the rounder returns a thin tree in the face with cost at most that of x. -/
structure Rounds {m n : ℕ} (G : Graph n m) (C : ℝ) (x : QVector m)
    (round : QVector m → Label m) : Prop where
  good (c : QVector m) : incidence (round c) ∈ G.good C (real x)
  cheap (c : QVector m) : cost (real c) (incidence (round c)) ≤ cost (real c) (real x)
/-- A support of edge subsets and their weights. -/
structure Result (m : ℕ) where
  support : Finset (Label m)
  weight : Label m → ℚ
/-- A positive, normalized solution on affinely independent columns with the prescribed means. -/
structure Basic (x : QVector m) (S : Finset (Label m)) (z : Result m) : Prop where
  sub : z.support ⊆ S
  positive : ∀ T ∈ z.support, 0 < z.weight T
  sum : (∑ T ∈ z.support, z.weight T) = 1
  mean : ∀ i, ∑ T ∈ z.support, (z.weight T : ℝ) * incidence T i = real x i
  basic : AffineIndependent ℝ ((↑) : ↥(z.support.image incidence) → EdgeVec m)
end Marginal
open Marginal

namespace Runtime
/-- Vertex count and list of endpoint pairs. -/
abbrev GraphData := ℕ × List (ℕ × ℕ)
/-- Binary vertex labels, with each pair framed in the list. -/
abbrev encGraphData := encProd encNat (encList (encProd encNat encNat))
/-- A graph together with its rational edge weights. -/
abbrev Point := GraphData × List ℚ
/-- Framed graph and list of rational weights. -/
abbrev encPoint := encProd encGraphData (encList encRat)
/-- Number vertices from zero and list endpoints in label order. -/
def graph (G : Graph n m) : GraphData :=
  (n, List.ofFn (fun e => ((G.src e).val, (G.dst e).val)))
/-- Append the vector in edge order. -/
def point (G : Graph n m) (x : QVector m) : Point :=
  (graph G,List.ofFn x)
/-- One membership bit per edge. -/
def maskOf (s : Finset (Fin n)) : List Bool := List.ofFn fun i => decide (i ∈ s)
variable {α β : Type}
/-- One deterministic machine on all inputs with polynomial bounds on time and work space. -/
def RunsInPolyTime (input : α ↪ List Bool) (output : β ↪ List Bool) (f : α → β) : Prop :=
  ∃ c d : ℕ, ComputableInTimeAndSpace f input output
    (fun x => c * ((input x).length + 2)^d) (fun x => c * ((input x).length + 2)^d)
end Runtime
open ThinTrees.Runtime

namespace DenseLP.Binary
/-- List of binary rationals. -/
abbrev encVec := encList encRat
end DenseLP.Binary

namespace RuntimeEllipsoid
/-- Encode a tree as its membership bits. -/
def label {m : ℕ} (T : Label m) := List.ofFn fun i => decide (i ∈ T)
end RuntimeEllipsoid

namespace RuntimeMarginal
open RuntimeEllipsoid (label)
open DenseLP.Binary (encVec)
/-- Graph, point and signed cost vector. -/
abbrev SignedInput := Point × List ℚ
/-- Encoding of a signed rounding instance. -/
abbrev encSignedInput := encProd encPoint encVec
/-- A list of trees and rational weights. -/
abbrev Output := List (List Bool × ℚ)
/-- Encoding of the weighted list. -/
abbrev encOutput := encList (encProd encBits encRat)
/-- List every tree of the support exactly once with its weight. -/
def Represents {m : ℕ} (z : Result m) (out : Output) : Prop :=
  ∃ L : List (Label m), L.Nodup ∧ L.toFinset = z.support ∧
    out = L.map (fun T => (label T,z.weight T))
/-- The machine returns a basic distribution on at most max 1 m admissible trees. -/
def Correct {n m : ℕ} (G : Graph n m) (C : ℝ) (x : QVector m) (out : Output) : Prop :=
  ∃ z : Result m, Represents z out ∧ Basic x z.support z ∧
    z.support.card ≤ max 1 m ∧
    (∀ T ∈ z.support, T ∈ G.trees ∧ incidence T ∈ G.face (real x) ∧ G.Thin C (real x) T) ∧
    RationalMarginals G C (real x)
/-- On feasible points, the machine returns the specified tree for each signed cost vector. -/
def SignedCorrect (C : ℝ) (round : SignedInput → List Bool) : Prop :=
  ∀ {n m : ℕ}, 0 < n → ∀ (G : Graph n m) (x : QVector m), real x ∈ G.poly →
    ∃ r, Rounds G C x r ∧ ∀ c, round (point G x,List.ofFn c) = label (r c)
/-- On feasible points, the output list gives the claimed distribution. -/
def MarginalCorrect (C : ℝ) (compute : Point → Output) : Prop :=
  ∀ {n m : ℕ}, 0 < n → ∀ (G : Graph n m) (x : QVector m), real x ∈ G.poly →
    Correct G C x (compute (point G x))
end RuntimeMarginal
open RuntimeMarginal

namespace Runtime.Reduction
/-- A function from a graph and point to a bit mask. -/
abbrev Face := Point → List Bool
/-- The mask encodes a thin tree of the prescribed face. -/
def FaceCorrect (Cf : ℝ) (face : Face) : Prop :=
  ∀ {n m : ℕ}, 0 < n → ∀ (G : Graph n m) (z : QVector m), real z ∈ G.poly →
    ∃ T ∈ G.faceBases (real z), face (point G z) = maskOf T ∧ G.Thin Cf (real z) T
end Runtime.Reduction

/-! ## Oracle computation for Theorem 1.4 -/

namespace Time
/-- Nonnegative integer polynomials generated by constants, identity, sums and products. -/
inductive Poly : (ℕ → ℕ) → Prop where
  | id : Poly (fun n => n)
  | const (c : ℕ) : Poly (fun _ => c)
  | add {f g} : Poly f → Poly g → Poly (fun n => f n + g n)
  | mul {f g} : Poly f → Poly g → Poly (fun n => f n * g n)
end Time

namespace ExecOracle
variable {A B : Type}
/-- A finite bit string. -/
abbrev Word := List Bool
/-- A Boolean oracle on bit strings. -/
abbrev Test := Word → Bool
/-- A sequence of queries. -/
abbrev Log := List Word
/-- Encode the list of query strings. -/
abbrev encLog := encList encBits
/-- The affirmative queries and all queries, in reverse order. -/
abbrev History := Log × Log
/-- Pair of encoded query logs. -/
abbrev encHistory := encProd encLog encLog
/-- Output the next mask or, when finished, a result. -/
abbrev Controller (A B : Type) := History × A → Option Word × B
/-- Transcript, query and one reply bit. -/
abbrev encAnswer := encProd encHistory (encProd encBits encBool)
/-- Optional query followed by the candidate output. -/
abbrev encRequest (eb : B ↪ Word) := encProd (encSilentOption encBits) eb
/-- Add a query and its answer to the transcript. -/
def record (p : History × Word × Bool) : History :=
  (if p.2.2 then p.2.1 :: p.1.1 else p.1.1,p.2.1 :: p.1.2)
/-- Perform one interaction, or keep the transcript after termination. -/
def advance (c : Controller A B) (o : Test) (x : A) (t : History) : History :=
  (c (t,x)).1.elim t (fun w => record (t,w,o w))
/-- Iterate from the empty transcript. -/
def state (c : Controller A B) (o : Test) (x : A) (j : ℕ) : History :=
  (advance c o x)^[j] ([],[])
/-- The controller output after j interactions. -/
def result (c : Controller A B) (o : Test) (x : A) (j : ℕ) := c (state c o x j,x)
/-- Charge the controller clock and, for a query, its length, one reply bit and the update clock. -/
def charge (ea : A ↪ Word) (c : Controller A B) (ask reply : ℕ → ℕ) (o : Test)
    (x : A) (j : ℕ) :=
  let t := state c o x j
  ask (encProd encHistory ea (t,x)).length +
    (result c o x j).1.elim 0 fun w =>
      w.length + 1 + reply (encAnswer (t,w,o w)).length
/-- Sum through the last controller invocation inclusive. -/
def totalCost (ea : A ↪ Word) (c : Controller A B) (ask reply : ℕ → ℕ) (o : Test)
    (x : A) (k : ℕ) :=
  ∑ j ∈ Finset.range (k+1), charge ea c ask reply o x j
/-- Uniform polynomial bounds on both machines, total time, query count and transcript length for every oracle. -/
def Costed (f : Test → A → B) (ea : A ↪ Word) (eb : B ↪ Word) (width : A → ℕ) : Prop :=
  ∃ (c : Controller A B) (ask reply p : ℕ → ℕ),
    Time.Poly ask ∧ Time.Poly reply ∧ Time.Poly p ∧
    ComputableInTimeAndSpace c (encProd encHistory ea) (encRequest eb)
      (fun r => ask (encProd encHistory ea r).length)
      (fun r => ask (encProd encHistory ea r).length) ∧
    ComputableInTimeAndSpace record encAnswer encHistory
      (fun r => reply (encAnswer r).length) (fun r => reply (encAnswer r).length) ∧
    ∀ o x, ∃ k ≤ p (ea x).length,
      (∀ j ≤ k, (encHistory (state c o x j)).length ≤ p (ea x).length) ∧
      (∀ j < k, ∃ w, (result c o x j).1 = some w ∧ w.length = width x) ∧
      result c o x k = (none,f o x) ∧ totalCost ea c ask reply o x k ≤ p (ea x).length
end ExecOracle

namespace Runtime.ExecSearch
/-- Signed input with prize in the cost field, accuracy and unary allowance. -/
abbrev Job := SignedInput × ℚ × ℕ
/-- Binary data followed by the unary allowance. -/
abbrev encJob := encProd encSignedInput (encProd encRat encUnary)
end Runtime.ExecSearch

namespace Runtime.CutPrize
open ThinTrees.Runtime.ExecSearch (Job)
open ThinTrees.ExecOracle (Test)
/-- Query length equals the number of prize entries. -/
def width (u : Job) := u.1.2.length
/-- With a correct independence oracle, the returned mask meets both the prize and cut bounds. -/
def Specification (K : ℝ) (a : Test → Job → List Bool) : Prop :=
  ∀ {n m} (G : Graph (n+1) m) (x p : QVector m) (η : ℚ)
    (B : Set (Label m)) (o : Test), G.UnitCuts (real x) →
    MoveSearch.Correct B (fun I => o (maskOf I)) → B.Nonempty → HasExchange B →
    real x ∈ independencePoly B → (∀ i, 0 ≤ real p i) → 0 < η → η < 1 →
    ∃ I ∈ independentSets B, a o ((point G x,List.ofFn p),η,⌈η⁻¹⌉₊) = maskOf I ∧
      (1-(η:ℝ))*cost (real p) (real x) ≤ cost (real p) (incidence I) ∧
      G.Thin (K / (η:ℝ)^20) (real x) I
end Runtime.CutPrize

/-! ## Main results -/

namespace Paper
/-- Theorem 1.1 (thm:cost). Cost-preserving globally thin trees. -/
theorem cost_preserving :
    ∃ (C : ℝ) (round : SignedInput → List Bool), 0 < C ∧
      RunsInPolyTime encSignedInput encBits round ∧ SignedCorrect C round ∧
      ∀ {n m : ℕ}, 0 < n → ∀ (G : Graph n m) (x : EdgeVec m), x ∈ G.poly →
        ∀ c : EdgeVec m, ∃ T ∈ G.trees, incidence T ∈ G.face x ∧
          G.Thin C x T ∧ cost c (incidence T) ≤ cost c x := by sorry
/-- Corollary 1.2 (cor:marginals). A common constant for rounding and exact marginals. -/
theorem exact_marginals :
    ∃ (C : ℝ) (round : SignedInput → List Bool) (weights : Point → RuntimeMarginal.Output),
      0 < C ∧ RunsInPolyTime encSignedInput encBits round ∧ SignedCorrect C round ∧
      RunsInPolyTime encPoint encOutput weights ∧ MarginalCorrect C weights ∧
      ∀ {n m : ℕ}, 0 < n → ∀ (G : Graph n m) (x : EdgeVec m), x ∈ G.poly →
        CostRounding G C x ∧
        (∃ (s : Finset (EdgeVec m)) (w : EdgeVec m → ℝ),
          s.card ≤ max 1 m ∧ (∀ y ∈ s, y ∈ G.good C x) ∧
          (∀ y ∈ s, 0 < w y) ∧ (∑ y ∈ s, w y) = 1 ∧
          (∀ e, ∑ y ∈ s, w y * y e = x e)) ∧
        (RationalPoint x → RationalMarginals G C x) := by sorry
/-- Theorem 1.3 (thm:face). Face-preserving globally thin tree. -/
theorem face_preserving :
    ∃ (Cf : ℝ) (f : Reduction.Face), 0 < Cf ∧
      (∀ {n m : ℕ}, 0 < n → ∀ (G : Graph n m) (x : EdgeVec m), x ∈ G.poly →
        ∃ T ∈ G.faceBases x, G.Thin Cf x T) ∧
      Reduction.FaceCorrect Cf f ∧ RunsInPolyTime encPoint encBits f := by sorry
/-- Theorem 1.4 (thm:prize). Deterministic approximate prize preservation. -/
theorem prize_preserving :
    ∃ (K : ℝ) (a : ExecOracle.Test → ExecSearch.Job → List Bool),
      0 < K ∧ CutPrize.Specification K a ∧
      ExecOracle.Costed a ExecSearch.encJob encBits CutPrize.width ∧
      ∀ η : ℝ, 0 < η → η < 1 →
      ∀ {n m : ℕ}, 0 < n → ∀ (G : Graph n m) (x : EdgeVec m), G.UnitCuts x →
        ∀ B : Set (Finset (Fin m)), B.Nonempty → HasExchange B →
        x ∈ independencePoly B →
        ∀ p : EdgeVec m, (∀ e, 0 ≤ p e) →
          ∃ I ∈ independentSets B, (1 - η) * cost p x ≤ cost p (incidence I) ∧
            G.Thin (K / η^20) x I := by sorry
end Paper
end ThinTrees
