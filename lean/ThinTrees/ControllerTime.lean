module

public import ThinTrees.FormSeriesBound
public import ThinTrees.SigningTimeProposals
public import ThinTrees.CostTimeRows
public import ThinTrees.PrizeRadii

@[expose] public section

/-! # Pricing the ingredient calls made by the signed-cost procedure

Repeated uses of the same face routine may be charged separately. The
numerical trace is for the very same query tree whose result is used in
augmentation. GLS and dKV calls are counted at their interfaces.
-/

noncomputable section
namespace ThinTrees.PrizeAlgorithm
open Marginal MoveSearch FaceAlgorithm

variable {n m Λ₀ : ℕ} {Cf : ℝ} {G : Graph (n+1) m} {q j : ℕ → ℕ}
    {x d p : QVector m} {η : ℚ} {o : Oracles m} {B : Set (Label m)} {oracle : Label m → Bool}

def ingredientBound (q j : ℕ → ℕ) (b : ℕ) :=
  faceBound Refined.width j b + workBound q b + totalGLS b + trialCount b

theorem ingredient_poly (hq : Time.Poly q) (hj : Time.Poly j) :
    Time.Poly (ingredientBound q j) :=
  .add (.add (.add (faceBound_poly Refined.width_poly hj) (work_poly hq)) totalGLS_poly) trial_poly

variable (A : Half m Λ₀) (F : FaceRoutine G Cf)
  (U : Procedures G Refined.width j)

def expense (x d p : QVector m) (η : ℚ) (oracle : Label m → Bool)
    (hx : real x ∈ G.poly) :=
  let b := inputSize (n+1) x d p η
  let path := A.logSearch G (walk G (F.run x)) p d η oracle 0 (Nat.clog 2 m + 1)
  U.charged hx + charges b ((A.solve F x d p η).cost oracle) path.2.length

def Priced (o : Oracles m) (q : ℕ → ℕ) (x d p : QVector m) (η : ℚ)
    (oracle : Label m → Bool) (hx : real x ∈ G.poly) :=
  let b := inputSize (n+1) x d p η
  let w := walk G (F.run x)
  let path := A.logSearch G w p d η oracle 0 (Nat.clog 2 m + 1)
  let I := (A.solve F x d p η).run oracle
  Half.Traced G w p η b (trialCount b) I path ∧
  ∃ L, NumericalTrace A G w p η o oracle b path.2 L ∧
    expense A F U x d p η oracle hx + (L.flatMap (fun e => e.glsLog o oracle p η)).length +
      (L.flatMap (fun e => e.dkvLog o oracle p η)).length ≤ ingredientBound q j b

theorem priced (hf : 0 < Cf) (hΛ : 1 ≤ Λ₀) (hm : Measured U F)
    (ha : A.queries = o.queries) (hr : A.run = o.run)
    (hq : Time.Poly q) (hj : Time.Poly j) (hor : RankQueries o q)
    (hx : real x ∈ G.poly) (ht : Correct B oracle) (hb : B.Nonempty) (hex : HasExchange B)
    (hd : ∀ i, 0 ≤ real d i) (hdx : ∀ i, real d i ≤ real x i) (hi : real d ∈ independencePoly B)
    (hp : ∀ i, 0 ≤ real p i) (he : (0:ℝ) < η) (hu : (η:ℝ) < 1) :
    Priced A F U o q x d p η oracle hx := by
  obtain ⟨⟨L,hL⟩,htrace,_,_,hc,_⟩ :=
    A.numerical_execution F (by omega) hf hΛ ha hr hq hor hx ht hb hex hd hdx hi hp he hu
  have hu' := (hm x hx).2.2.2.trans ((faceBound_poly Refined.width_poly hj).mono
    (show n+1+m+Marginal.bits x ≤ inputSize (n+1) x d p η by unfold inputSize; omega))
  exact ⟨htrace,L,hL,Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hu' hc) hL.gls) hL.dkv⟩

end ThinTrees.PrizeAlgorithm

namespace ThinTrees.CostLP
open Marginal PrizeAlgorithm FaceAlgorithm

variable {n m Λ₀ : ℕ} {Cf : ℝ} {G : Graph (n+1) m} {q j f : ℕ → ℕ}
  {x c : QVector m} {o : Oracles m} (A : Half m Λ₀) (F : FaceRoutine G Cf)
  (U : Procedures G Refined.width j) (D : IntegerCut.Solver) (S : TableSolver f)

/-- The second search is run at the primal point. Its independent-set
oracle supplies the exact calls on the adaptive prize path. -/
def Nested (o : Oracles m) (q : ℕ → ℕ) (x c : QVector m) :=
  let L := IntegerCut.routine D m
  let zp := S.lp.solve (L.build (n+1) G x).1 (cap x) c
  let test := (L.build (n+1) G zp.1).1.test Finset.univ
  ∃ hz : real zp.1 ∈ G.poly, Priced A F U o q zp.1 zp.1 zp.2 (1/2) test hz ∧
    (plan A F zp.1 zp.2).run test = controller A F D S.lp x c

theorem nested (hf : 0 < Cf) (hΛ : 1 ≤ Λ₀) (hm : Measured U F)
    (ha : A.queries = o.queries) (hr : A.run = o.run)
    (hq : Time.Poly q) (hj : Time.Poly j) (hor : RankQueries o q)
    {b Q N : ℕ} (h : Signed A F (IntegerCut.routine D m) S.lp x c N Q b
        (controller A F D S.lp x c)) : Nested A F U D S o q x c := by
  let L := IntegerCut.routine D m
  let zp := S.lp.solve (L.build (n+1) G x).1 (cap x) c
  obtain ⟨hc,_,_,hs,he,_⟩ := h.solution
  have hz : real zp.1 ∈ G.poly := ((h.first.formulation.exact _).mp hc.primal).1
  obtain ⟨hT,_⟩ := F.spec zp.1 hz
  exact ⟨hz,priced A F U hf hΛ hm ha hr hq hj hor hz
    (hs.formulation.independence (by omega) hz) ⟨_,hT⟩ (G.face_exchange _)
    (G.nonneg hz) (fun _ => le_rfl) (G.face_independent hz) (p := zp.2)
    (fun i => by unfold real; exact_mod_cast hc.sign i) (by norm_num) (by norm_num),he⟩

end ThinTrees.CostLP
