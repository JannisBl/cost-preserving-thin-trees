module

public import ThinTrees.BinaryAlgorithms

@[expose] public section

/-! The binary-length form of the oracle bounds. This statement counts
the actual calls to both midpoint controllers. It does not require the
stronger ledger of their internal numerical costs. -/

noncomputable section
namespace ThinTrees
open Marginal CostLP FaceAlgorithm PrizeAlgorithm

namespace OptimizationRoutines

variable (R : OptimizationRoutines) (signing : Discrepancy.MatrixSigning)

/-- Outputs and bounds for a single graph. All four routines share
the fixed solvers and constants, and all objective queries count. -/
structure QueryRun {n m Λ : ℕ} {Cf : ℝ} {G : Graph (n+1) m} (A : Half m Λ)
    (F : FaceRoutine G Cf) (e : ℕ) : Prop where
  face : ∀ x (hx : real x ∈ G.poly),
    let U := R.procedures signing G
    let T := (U.evaluate hx).1
    T ∈ G.faceBases (real x) ∧ G.Thin Cf (real x) T ∧
    Fintype.card (U.product x hx).InitialRecord ≤ 2*m*n ∧
    U.charged hx + U.extra (R.proposalCost signing G) hx ≤ ((BinaryInput.base G x).length+2)^e
  prize : ∀ (η : ℚ), (0:ℝ) < η → (η:ℝ) < 1 →
    ∀ (x y p : QVector m) (hx : real x ∈ G.poly), (∀ i, 0 ≤ real y i) →
      (∀ i, real y i ≤ real x i) → (∀ i, 0 ≤ real p i) →
    ∀ B : Set (Label m), B.Nonempty → HasExchange B → real y ∈ independencePoly B →
    ∀ oracle, MoveSearch.Correct B oracle →
      let U := R.procedures signing G
      let plan := A.solve F x y p η
      let I := plan.run oracle
      let b := inputSize (n+1) x y p η
      let w := walk G (F.run x)
      let path := A.logSearch G w p y η oracle 0 (Nat.clog 2 m + 1)
      let limit := ((BinaryInput.prize G x y p η).length + ⌈η⁻¹⌉₊ + 2)^e
      I ∈ independentSets B ∧
      (1-(η:ℝ))*cost (real p) (real y) ≤ cost (real p) (incidence I) ∧
      G.Thin (PrizeAlgorithm.constant Cf Λ/(η:ℝ)^20) (real x) I ∧
      plan.cost oracle ≤ limit ∧
      ∃ L, NumericalTrace A G w p η (R.prize m) oracle b path.2 L ∧
        expense A F U x y p η oracle hx +
          (L.flatMap (fun z => z.glsLog (R.prize m) oracle p η)).length +
          (L.flatMap (fun z => z.dkvLog (R.prize m) oracle p η)).length +
          U.extra (R.proposalCost signing G) hx ≤ limit
  joint : ∀ x, real x ∈ G.poly →
    let U := R.procedures signing G
    let W := R.proposalCost signing G
    let D := R.cuts
    let S := R.pricedLP
    let round := controller A F D S.lp x
    Guarantee G (combined Cf Λ) x R.ellipsoid R.basic round ∧
      (∀ c, signedWork A F U W D S R.queries x c ≤ ((BinaryInput.signed G x c).length+2)^e) ∧
      actualMasterWork A F U W D S R.ellipsoid R.basic R.queries x ≤
        ((BinaryInput.base G x).length+2)^e

def QueryRuns (Cf : ℝ) (Λ e : ℕ) : Prop :=
  ∀ m, ∃ A : Half m Λ, A.queries = (R.prize m).queries ∧ A.run = (R.prize m).run ∧
    ∀ {n} (G : Graph (n+1) m), ∃ F : FaceRoutine G Cf, R.QueryRun signing A F e

theorem queries_binary {Cf : ℝ} {Λ s d : ℕ} (hr : R.Runs signing Cf Λ s d)
    (hf : Time.Poly R.faceBudget) (hp : Time.Poly R.prizeBudget) :
    ∃ e, R.QueryRuns signing Cf Λ e := by
  obtain ⟨a,ha⟩ := hf.power_bound
  obtain ⟨b,hb⟩ := hp.power_bound
  let e := a+b+s+d
  have lift {i x y z : ℕ} (h : x ≤ (y+2)^i) (hy : y ≤ z) (hi : i ≤ e) :
      x ≤ (z+2)^e := h.trans ((Nat.pow_le_pow_left (Nat.add_le_add_right hy _) _).trans
        (Nat.pow_le_pow_right (by omega) hi))
  refine ⟨e,?_⟩
  intro m
  obtain ⟨A,hq,hA,h⟩ := hr m
  refine ⟨A,hq,hA,?_⟩
  intro n G
  obtain ⟨F,hF⟩ := h G
  refine ⟨F,?_,?_,?_⟩
  · intro x hx U T
    obtain ⟨he,hcopies,_⟩ := hF.face x hx
    obtain ⟨ht,hs⟩ := F.spec x hx
    rw [he] at ht hs
    exact ⟨ht,hs,hcopies,lift ((hF.face_work x hx).trans (ha _))
      (Nat.le_of_succ_le (BinaryInput.base_bound hx)) (by unfold e; omega)⟩
  · intro η hl hu x y p hx hy hyx hpos B hne hex hi oracle ho U plan I z w path limit
    obtain ⟨_,hm,hp',ht⟩ := hF.prize η hl hu x y p hx hy hyx hpos B hne hex hi oracle ho
    obtain ⟨_,L,hL,hc⟩ := hF.prize_work η hl hu x y p hx hy hyx hpos B hne hex hi oracle ho
    have hlimit := lift (hc.trans (hb _)) (BinaryInput.prize_bound hx y p η) (by unfold e; omega)
    refine ⟨hm,hp',ht,le_trans ?_ hlimit,L,hL,hlimit⟩
    have ht' : plan.cost oracle ≤ expense A F U x y p η oracle hx := by
      unfold expense PrizeAlgorithm.charges
      exact (Nat.le_add_right _ _).trans (Nat.le_add_left _ _)
    exact ht'.trans (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans
      (Nat.le_add_right _ _))
  intro x hx U W D S round
  obtain ⟨hg,_,hs,hd⟩ := hF.joint x hx
  exact ⟨hg,fun c => lift (hs c).2 (BinaryInput.signed_bound hx c) (by unfold e; omega),
    lift hd (Nat.le_of_succ_le (BinaryInput.base_bound hx)) (by unfold e; omega)⟩

end OptimizationRoutines
end ThinTrees
