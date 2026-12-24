module

public import ThinTrees.PrizeTime
public import ThinTrees.HalfTime
public import ThinTrees.OptTimeMin

@[expose] public section

/-! # Numerical transcript for the prize theorem

Every recorded nonempty halving call is expanded into its adaptive GLS
queries and its final deletion SDP. The expansion preserves the order of
the recorded calls, the signs, and the set returned to the next level.
-/

namespace ThinTrees.PrizeAlgorithm
open Optimization Marginal MoveSearch Midpoint

variable {m n b Λ₀ : ℕ} {G : Graph n m} {w : List (Fin n)} {x d p : QVector m}
  {η : ℚ} {B : Set (Label m)} {oracle : Label m → Bool} {o : Oracles m}

def totalGLS (b : ℕ) := trialCount b * halfTests b (levelBound b)
def terminalSize (b : ℕ) := b + 2*b*(2*b*(2*b))
def terminalWidth (b : ℕ) := levelBound b + levelBound b + 4
def totalWidth (b : ℕ) := thresholdWidth (levelBound b)

theorem totalGLS_poly : Time.Poly totalGLS :=
  trial_poly.mul (halfTests_poly .id level_poly)

theorem terminalSize_poly : Time.Poly terminalSize := by
  let h := (Time.Poly.const 2).mul .id
  exact Time.Poly.id.add (h.mul (h.mul h))

theorem terminalWidth_poly : Time.Poly terminalWidth :=
  (level_poly.add level_poly).add (.const 4)

theorem totalWidth_poly : Time.Poly totalWidth := threshold_poly.comp level_poly

theorem totalDimension_poly : Time.Poly (fun b => dimension (levelBound b)) :=
  layout_poly.comp level_poly

/-- The coordinates appearing in the rational dKV answer. Zero and fixed
coordinates are included for an upper bound on the dimension. -/
abbrev DeletionCoordinate (O : Label m) :=
  let V := ↥O × Bool
  ↥O ⊕ (V × V × V)

theorem terminal_size (O : Label m) (hm : m ≤ b) :
    Fintype.card (DeletionCoordinate O) ≤ terminalSize b := by
  have hO : O.card ≤ b := (show O.card ≤ m by simpa using Finset.card_le_univ O).trans hm
  simp only [DeletionCoordinate,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_bool,Fintype.card_coe,terminalSize,mul_comm O.card 2]
  gcongr

structure Numerical (m : ℕ) where
  c : Call m
  cfg : Parameters (oddSet c.state)

namespace Numerical

variable (e : Numerical m) (o : Oracles m) (oracle : Label m → Bool) (p : QVector m) (η : ℚ)

def tests := e.cfg.numerical (o.searcher (2^e.c.level)) (2^e.c.level) (base e.c.state) p
  (accuracy η e.c.level) oracle

def terminal := Parameters.terminalPlan (oddSet e.c.state) (accuracy η e.c.level)
  ((e.tests o oracle p η).run e.cfg.testOracle)

def glsLog := (e.tests o oracle p η).logQueries e.cfg.testOracle

def dkvLog := (e.terminal o oracle p η).logQueries (Function.uncurry e.cfg.solve)

def answer := (e.terminal o oracle p η).run (Function.uncurry e.cfg.solve)

end Numerical

structure NumericalTrace (A : Half m Λ₀) (G : Graph n m) (w : List (Fin n)) (p : QVector m)
    (η : ℚ) (o : Oracles m) (oracle : Label m → Bool) (b : ℕ)
    (calls : List (Call m)) (L : List (Numerical m)) : Prop where
  sequence : L.map Numerical.c = calls
  prepared : ∀ e ∈ L, Ready o p (accuracy η e.c.level) e.cfg (levelBound b)
  original : ∀ e ∈ L, e.c.Valid G w p η b ∧ Prepared o e.c.guess (oddSet e.c.state)
    (endpoints G w (oddSet e.c.state)) p (accuracy η e.c.level) e.cfg
  same : ∀ e ∈ L, e.answer o oracle p η =
    (A.increments G w p η e.c.guess e.c.level e.c.state).run oracle
  coordinates : ∀ e ∈ L,
    Fintype.card (DeletionCoordinate (oddSet e.c.state)) ≤ terminalSize b
  gls : (L.flatMap (fun e => e.glsLog o oracle p η)).length ≤ totalGLS b
  gls_size : ∀ q ∈ L.flatMap (fun e => e.glsLog o oracle p η),
    SmallQuery (levelBound b) q.2
  dkv_count : (L.flatMap (fun e => e.dkvLog o oracle p η)).length = calls.length
  dkv : (L.flatMap (fun e => e.dkvLog o oracle p η)).length ≤ trialCount b
  dkv_size : ∀ q ∈ L.flatMap (fun e => e.dkvLog o oracle p η),
    Bits (terminalWidth b) q.2

private theorem flat_cost {α δ : Type} {L : List α} {f : α → List δ} {k : ℕ}
    (h : ∀ x ∈ L, (f x).length ≤ k) : (L.flatMap f).length ≤ L.length*k := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,add_comm _ k]
    exact Nat.add_le_add (h x List.mem_cons_self) (ih fun i hi => h i (List.mem_cons_of_mem _ hi))

private theorem flat_one {α δ : Type} {L : List α} {f : α → List δ}
    (h : ∀ x ∈ L, (f x).length = 1) : (L.flatMap f).length = L.length := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,h x List.mem_cons_self,
      ih (fun i hi => h i (List.mem_cons_of_mem _ hi)),add_comm]

theorem Half.Traced.numerical {A : Half m Λ₀} {I : Label m} {path : Label m × List (Call m)}
    (h : Half.Traced G w p η b (trialCount b) I path)
    (hr : A.run = o.run) (hm : m ≤ b) (oracle : Label m → Bool) :
    ∃ L, NumericalTrace A G w p η o oracle b path.2 L := by
  classical
  have valid (c : {c : Call m // c ∈ path.2}) := h.calls c.val c.property
  let cfg (c : {c : Call m // c ∈ path.2}) := (prepareData o (valid c).inputs).val
  have he (c : {c : Call m // c ∈ path.2}) : A.increments G w p η c.val.guess c.val.level c.val.state =
      (cfg c).plan (o.searcher (2^c.val.level)) (2^c.val.level) (base c.val.state) p
        (accuracy η c.val.level) := by
    rw [Half.increments,ite_eq_right (valid c).odd.ne_empty,hr]
    simp [Oracles.run,(valid c).inputs,cfg]
  have hs (c : {c : Call m // c ∈ path.2}) := (prepareData o (valid c).inputs).property.bounds (valid c).bounds (valid c).inputs
  let L := path.2.attach.map fun c => Numerical.mk c.val (cfg c)
  have seq : L.map Numerical.c = path.2 := by simp [L,Function.comp_def]
  have len : L.length = path.2.length := by simp [L]
  have ready (e) (he' : e ∈ L) : Ready o p (accuracy η e.c.level) e.cfg (levelBound b) := by
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp he'
    exact hs c
  have hlog (e) (he' : e ∈ L) :=
    (ready e he').solver_calls (o.searcher (2^e.c.level)) (2^e.c.level) (base e.c.state) oracle
  have nd : (L.flatMap (fun e => e.dkvLog o oracle p η)).length = path.2.length := by
    rw [← len]
    apply flat_one
    intro e he'
    rw [Numerical.dkvLog,Plan.log_length]
    exact (hlog e he').2.2.1
  refine ⟨L, seq, ready, ?_, ?_, fun _ _ => terminal_size _ hm, ?_, ?_, nd,
    nd.le.trans h.length, ?_⟩
  · intro e he'
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp he'
    exact ⟨valid c,(prepareData o (valid c).inputs).property⟩
  · intro e he'
    have ht := (hlog e he').2.2.2.2
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp he'
    rw [he c]
    exact ht
  · unfold totalGLS
    refine (flat_cost (k := halfTests b (levelBound b)) ?_).trans
      (Nat.mul_le_mul_right _ (len.le.trans h.length))
    intro e he'
    rw [Numerical.glsLog,Plan.log_length]
    apply (hlog e he').1.trans
    have hcard : (oddSet e.c.state).card ≤ b :=
      (show (oddSet e.c.state).card ≤ m by simpa using Finset.card_le_univ (oddSet e.c.state)).trans hm
    unfold halfTests
    gcongr
  · intro q hq
    obtain ⟨e,he',hq⟩ := List.mem_flatMap.mp hq
    exact (hlog e he').2.1 q hq
  · intro q hq
    obtain ⟨e,he',hq⟩ := List.mem_flatMap.mp hq
    exact (hlog e he').2.2.2.1 q hq

variable {Cf : ℝ}
/-- The numerical calls for the same execution and output as the prize
theorem. The input parameters and solver interfaces are unchanged. -/

theorem Half.numerical_execution (A : Half m Λ₀) (F : FaceRoutine G Cf)
    (hn : 0 < n) (hf : 0 < Cf) (hΛ : 1 ≤ Λ₀)
    (hq : A.queries = o.queries) (hr : A.run = o.run)
    {f : ℕ → ℕ} (hpoly : Time.Poly f) (hor : RankQueries o f)
    (hx : real x ∈ G.poly) (ht : Correct B oracle) (hb : B.Nonempty) (hex : HasExchange B)
    (hd : ∀ i, 0 ≤ real d i) (hdx : ∀ i, real d i ≤ real x i) (hi : real d ∈ independencePoly B)
    (hp : ∀ i, 0 ≤ real p i) (he : (0:ℝ) < η) (hu : (η:ℝ) < 1) :
    let b := inputSize n x d p η
    let w := walk G (F.run x)
    let path := A.logSearch G w p d η oracle 0 (Nat.clog 2 m + 1)
    let plan := A.solve F x d p η
    let I := plan.run oracle
    (∃ L, NumericalTrace A G w p η o oracle b path.2 L) ∧
    Traced G w p η b (trialCount b) I path ∧ w.length ≤ 2*m+1 ∧
    plan.cost oracle ≤ queryLimit f b ∧
    charges b (plan.cost oracle) path.2.length ≤ workBound f b ∧
    I ∈ independentSets B ∧ (1-(η:ℝ))*cost (real p) (real d) ≤ cost (real p) (incidence I) ∧
    G.Thin (constant Cf Λ₀/(η:ℝ)^20) (real x) I := by
  obtain ⟨h,l,q,c,_,out⟩ :=
    A.execution F hn hf hΛ hq hr hpoly hor hx ht hb hex hd hdx hi hp he hu
  exact ⟨h.numerical hr (input_size n x d p he hu).edges oracle,h,l,q,c,out⟩

end ThinTrees.PrizeAlgorithm
