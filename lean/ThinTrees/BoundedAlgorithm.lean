module

public import ThinTrees.CheckedWork
public import ThinTrees.ExpandedSigned

@[expose] public section

/-! # The four rational algorithms on one family of oracle implementations

Fix all the solver functions. There is one uniform exponent for the
signed and marginal routines each. The prize routine uses the input
length augmented by the reciprocal accuracy. Both occurrences of the
face routine on a signed query use the guarded proposal loop.
-/

noncomputable section
namespace ThinTrees
open Marginal CostLP PrizeAlgorithm FaceAlgorithm
open Refined.Proposal (pipeline bound)

variable {n m Λ : ℕ} {Cf : ℝ} {G : Graph (n+1) m} {q j f : ℕ → ℕ}

def guardedFace (D : IntegerCut.Solver) (V : Solvers j) (lp : Site.Demand.Table.BasicSolver)
    (G : Graph (n+1) m) : Procedures G Refined.width j :=
  Procedures.from_prep V (IntegerCut.routine D m) (prepare D G) (pipeline D V lp.toSolver G)

/-- All conclusions describe the very same face and halving routines. -/
structure BoundedRun (A : Half m Λ) (F : FaceRoutine G Cf) (U : Procedures G Refined.width j)
    (W : ProposalCost G) (D : IntegerCut.Solver) (S : TableSolver f) (E : Ellipsoid)
    (basic : BasicLP) (o : Oracles m) (q : ℕ → ℕ) (s d : ℕ) : Prop where
  proposal : W.Bounded (bound j)
  face : Measured U F
  face_work : ∀ z (hz : real z ∈ G.poly),
    U.charged hz + U.extra W hz ≤ expandedFaceBound j (bound j) (n+1+m+Marginal.bits z)
  prize : PrizeGuarantee G (PrizeAlgorithm.constant Cf Λ) o (A.solve F)
  prize_work : ∀ (η : ℚ), (0:ℝ) < η → (η:ℝ) < 1 →
    ∀ (x y p : QVector m) (hx : real x ∈ G.poly), (∀ i, 0 ≤ real y i) →
      (∀ i, real y i ≤ real x i) → (∀ i, 0 ≤ real p i) →
    ∀ B : Set (Label m), B.Nonempty → HasExchange B → real y ∈ independencePoly B →
    ∀ oracle, MoveSearch.Correct B oracle →
      ExpandedPriced A F U W o q (bound j) x y p η oracle hx
  joint : ∀ x, real x ∈ G.poly →
    let oracle := controller A F D S.lp x
    Guarantee G (combined Cf Λ) x E basic oracle ∧
    Verified A F D S.lp E basic x q f ∧
    (∀ c, Nested A F U D S o q x c ∧
      signedWork A F U W D S q x c ≤ (n+1+m+Marginal.bits x+Marginal.bits c+2)^s) ∧
    actualMasterWork A F U W D S E basic q x ≤ (n+1+m+Marginal.bits x+2)^d

def BoundedFamily (D : IntegerCut.Solver) (lp : Site.Demand.Table.BasicSolver)
    (S : TableSolver f) (E : Ellipsoid) (basic : BasicLP) (q j : ℕ → ℕ)
    (Cf : ℝ) (Λ s d : ℕ) : Prop :=
  ∀ m (o : Oracles m), RankQueries o q →
    ∃ A : Half m Λ, A.queries = o.queries ∧ A.run = o.run ∧
    ∀ {n} (G : Graph (n+1) m) (V : Solvers j), ∃ F : FaceRoutine G Cf,
      BoundedRun A F (guardedFace D V lp G) (Refined.Proposal.cost D V lp G)
        D S E basic o q s d

/-- The cutoff used to prove the existence of a uniform constant is
absent from the code of the proposal, face and prize procedures. -/
theorem bounded_algorithm (signing : Discrepancy.RankOneSigning) (ls : LightSpanner)
    (lp : Site.Demand.Table.BasicSolver) (D : IntegerCut.Solver) (S : TableSolver f)
    (E : Ellipsoid) (basic : BasicLP) (hq : Time.Poly q) (hj : Time.Poly j)
    (rank : RankInput j) :
    Nonempty (Solvers j) ∧ Time.Poly (bound j) ∧
    Time.Poly (expandedFaceBound j (bound j)) ∧
    Time.Poly (expandedIngredientBound q j (bound j)) ∧
    ∃ (Cf : ℝ) (Λ s d : ℕ), 0 < Cf ∧ 1 ≤ Λ ∧ 0 < PrizeAlgorithm.constant Cf Λ ∧
      0 < combined Cf Λ ∧ BoundedFamily D lp S E basic q j Cf Λ s d := by
  have hp := Refined.Proposal.poly hj
  obtain ⟨τ,hτ⟩ := Refined.Proposal.cutoff (q := j)
  obtain ⟨_,Cf,hf,hface⟩ := face_of_near Refined.width_poly hj τ (by norm_num : (0:ℝ) ≤ 205)
  obtain ⟨Λ,_,hΛ,hc,run⟩ := reduction_run D S E basic ls hq hj hf
  obtain ⟨s,hs⟩ := uniform_signed_work D S E basic Cf hq hj hp
  obtain ⟨d,hd⟩ := uniform_actual_work D S E basic Cf hq hj hp
  refine ⟨solvers_exist signing.ej rank,hp,expandedFace_poly hj hp,
    expandedIngredient_poly hq hj hp,Cf,Λ,s,d,hf,hΛ,PrizeAlgorithm.constant_pos hf _,hc,?_⟩
  intro m o ho
  obtain ⟨A,ha,hr,hspec⟩ := run m o ho
  refine ⟨A,ha,hr,?_⟩
  intro n G V
  obtain ⟨F,hm⟩ := hface _ (hτ G D V lp.toSolver) V (IntegerCut.routine D m)
    (prepare D G) (membership D G (by omega))
  let U := guardedFace D V lp G
  let W := Refined.Proposal.cost D V lp G
  have hw : W.Bounded (bound j) := Refined.Proposal.bounded D V lp G hj
  have r := hspec F U hm
  refine ⟨F,hw,hm,fun _ hz => Procedures.expanded_charged W U hj hp hw hz,r.prize,?_,?_⟩
  · intro η he hu x y p hx hy hyx hpos B hb hex hi oracle ht
    exact (r.numerical η he hu x y p hx hy hyx hpos B hb hex hi oracle ht).expand hj hp hw
  intro x hx
  obtain ⟨hg,hv,hn,_⟩ := r.joint x hx
  exact ⟨hg,hv,fun c => ⟨hn c,hs A F U W hw x c hv⟩,hd A F U W hw x hx hv⟩

end ThinTrees
