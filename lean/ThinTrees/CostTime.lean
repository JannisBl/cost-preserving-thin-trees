module

public import ThinTrees.CostTimeQueries
public import ThinTrees.FrameTime

@[expose] public section

/-! # Input lengths and resource bounds for a signed-cost query

The bounds count minimum cuts, the explicit linear program, independence
queries of the prize routine and augmentation, and their graph scans.
The LP has one extra row per original label. The solver's bound on
returned rational numbers is kept separate from its optimality contract.
-/

namespace ThinTrees.CostLP
open Finset Marginal MoveSearch PrizeAlgorithm

variable {m n b N Q Λ₀ : ℕ} {x c : QVector m} {G : Graph n m} {Cf : ℝ}

/-- Every partial sum in the exact comparison of candidate shores fits
this width, including partial sums in either order. -/
theorem subset_sum_bits (x : QVector m) (S : Label m) :
    width (∑ i ∈ S, x i) ≤ m*(Marginal.bits x + 1)+1 := by
  have hx (i : Fin m) : Frame.Sized (Marginal.bits x) (x i) := by
    obtain ⟨p,q,hq,hp,hd,he⟩ := input_bits x i
    exact ⟨p,q,by omega,hp,by simpa using hd,by simpa using he⟩
  obtain ⟨p,q,hq,hp,hd,he⟩ := Frame.Sized.sum S hx
  refine (width_bound hq hp hd he).trans ?_
  have hs : S.card ≤ m := by simpa using card_le_univ S
  gcongr

/-- Padded dense table with room for the row senses, objective, RHS,
signed numerators and denominators. Structural entries are 0, ±1 or
the mass of a leaf, bounded by its order. -/
def tableSize (P : Formulation m) (b c : QVector m) :=
  (P.rows+m+2) * (m+P.auxCount+2) * (2*(P.maxOrder+Marginal.bits b+Marginal.bits c+2)+2)

def tableBound (n m b h : ℕ) :=
  ((n+1)*Formulation.rowBound n m+m+2) * (m+(n+1)*(n*n*m)+2) * (2*(n+(b+2)+h+2)+2)

/-- A polynomial output-width bound for the standard rational LP solver.
Optimality alone does not bound a solver's choice among degenerate dual
optima. This contract concerns only the generic solver on its input table. -/
structure OutputBound (lp : PrimalDual) (f : ℕ → ℕ) : Prop where
  poly : Time.Poly f
  output : ∀ {r : ℕ} (P : Formulation r) (b c : QVector r),
    let zp := lp.solve P b c
    Certificate P b c zp.1 zp.2 →
    Marginal.bits zp.1 ≤ f (tableSize P b c) ∧ Marginal.bits zp.2 ≤ f (tableSize P b c)

theorem table_bound (L : CutRoutine m) (hn : 0 < n) (hx : real x ∈ G.poly) (hc : Marginal.bits c ≤ N) :
    tableSize (L.build n G x).1 (cap x) c ≤ tableBound n m (Marginal.bits x) N := by
  obtain ⟨h,_⟩ := L.build_spec n hn le_rfl hx
  have ho := (L.size_rec n hx hn le_rfl le_rfl).2.2
  have hr := h.size.trans (Nat.mul_le_mul_right _ (show max 1 (n-1) ≤ n+1 by omega))
  have hv := h.vars.trans (Nat.mul_le_mul_right _ (show max 1 (n-1) ≤ n+1 by omega))
  have hb := cap_bits x
  unfold tableSize tableBound
  gcongr

def cutCount (n : ℕ) := 2*(n+1)*n^3

def scanCount (n m : ℕ) := 2*(n+1)*independentBound n m

/-- A complete build with bounds on all recursive cut instances and
on every call of the resulting independence oracle. -/
structure Built (L : CutRoutine m) (G : Graph n m) (x : QVector m) (b : ℕ) : Prop where
  formulation : (L.build n G x).1.Models G (real x)
  inputs : L.Sized n b n G x
  calls : (L.build n G x).2 ≤ cutCount n
  nodes : (L.build n G x).1.nodes ≤ 2*(n+1)
  test : ∀ I, let v := (L.build n G x).1.measured univ I
    (v.1 = true ↔ I ∈ independentSets (G.faceBases (real x))) ∧ v.2 ≤ scanCount n m

theorem built (L : CutRoutine m) (hn : 0 < n) (hx : real x ∈ G.poly)
    (hb : Marginal.bits x ≤ b) : Built L G x b := by
  obtain ⟨hf,hc⟩ := L.build_spec n hn le_rfl hx
  obtain ⟨hs,hv,ho⟩ := L.size_rec n hx hn le_rfl hb
  have h : CutRoutine.batches n ≤ 2*(n+1) := by unfold CutRoutine.batches; omega
  refine ⟨hf,hs,hc.trans (Nat.mul_le_mul_right _ h),hv.trans h,fun I => ?_⟩
  obtain ⟨he,ht⟩ := Formulation.measured_spec _ univ I ho
  exact ⟨by rw [he]; exact hf.independence hn hx I, ht.trans (Nat.mul_le_mul_right _ (hv.trans h))⟩

/-- Evaluate the measured cost of exactly the queries on the executed
branch of the adaptive independence plan. -/
def inspect (P : Formulation m) : IndependencePlan m (Label m) → ℕ
  | .done _ => 0
  | .ask I k => (P.measured univ I).2 + inspect P (k (P.test univ I))

theorem inspect_bound (P : Formulation m) (plan : IndependencePlan m (Label m))
    (h : ∀ I, (P.measured univ I).2 ≤ N) :
    inspect P plan ≤ plan.cost (P.test univ) * N := by
  induction plan with
  | done => simp [inspect,Plan.cost]
  | ask I k ih =>
    rw [inspect,Plan.cost,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih _) (h I)

variable (A : Half m Λ₀) (F : FaceRoutine G Cf) (L : CutRoutine m) (lp : PrimalDual)
  {f : ℕ → ℕ}

structure Signed (x c : QVector m) (N Q b : ℕ) (T : Label m) : Prop where
  first : Built L G x (Marginal.bits x)
  input : tableSize (L.build n G x).1 (cap x) c ≤ tableBound n m (Marginal.bits x) N
  solution : let zp := lp.solve (L.build n G x).1 (cap x) c
    Certificate (L.build n G x).1 (cap x) c zp.1 zp.2 ∧ Marginal.bits zp.1 ≤ b ∧ Marginal.bits zp.2 ≤ b ∧
    Built L G zp.1 b ∧
    let H := (L.build n G zp.1).1
    let R := plan A F zp.1 zp.2
    R.run (H.test univ) = T ∧ R.cost (H.test univ) ≤ queryCount m Q ∧
    inspect H R ≤ queryCount m Q * scanCount n m

theorem signed (hn : 0 < n) (hf : 0 < Cf) (hΛ : 1 ≤ Λ₀) (hx : real x ∈ G.poly)
    (hQ : ∀ k < 8*m, A.queries k ≤ Q) (hlp : OutputBound lp f) (hc : Marginal.bits c ≤ N) :
    Signed A F L lp x c N Q (f (tableBound n m (Marginal.bits x) N))
      ((A.components F hn hf hΛ).oracle L lp x c) := by
  let P := (L.build n G x).1
  let zp := lp.solve P (cap x) c
  have h := built L hn hx le_rfl
  have hb := table_bound L hn hx hc
  have hsol : Certificate P (cap x) c zp.1 zp.2 := certificate lp h.formulation hx c
  obtain ⟨hz,hp⟩ := hlp.output _ _ _ hsol
  have he := hlp.poly.mono hb
  have hz' := ((h.formulation.exact _).mp hsol.primal).1
  have hb' := built L hn hz' (hz.trans he)
  have hq := plan_spec A F hn hf hΛ L hz' hsol.sign hQ
  refine ⟨h,hb,hsol,hz.trans he,hp.trans he,hb',run_plan A F hn hf hΛ L lp x c,hq,?_⟩
  exact (inspect_bound _ _ (fun I => (hb'.test I).2)).trans (Nat.mul_le_mul_right _ hq)

end ThinTrees.CostLP
