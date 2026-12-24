module

public import ThinTrees.OptTimeBisection
public import ThinTrees.OptTimeScan

@[expose] public section

/-! # Adaptive numerical calls in deterministic prize halving

Fix the independence oracle and expose the two value queries at every
successful signing decision. Replace each by its ellipsoid bisection,
then make a single terminal SDP query and reuse the answer at every label.
The resulting set is exactly the one computed by the independence plan.
-/

namespace ThinTrees.MoveSearch

variable {m : ℕ} (searcher : MinPlan m) (k : ℕ) (a : Fin m → ℕ)
  (oracle : Subsets m → Bool)

def children : ℕ → Subsets m → Subsets m → Plan (Subsets m × Subsets m) ℚ (Subsets m)
  | 0, _, R => .done R
  | n+1, U, R =>
    if U = ∅ then .done R else
    match (search searcher k a U R).run oracle with
    | none => .done R
    | some t =>
      let W := rest U t
      .ask (W,right R t) fun x => .ask (W,left R t) fun y =>
        children n W (if x ≤ y then left R t else right R t)

theorem children_run (est : Estimate m) (n : ℕ) (U R : Subsets m) :
    (children searcher k a oracle n U R).run (Function.uncurry est) =
      (sign searcher k a est n U R).run oracle := by
  induction n generalizing U R with
  | zero => rfl
  | succ n ih =>
    rw [children,sign]
    split
    · rfl
    rw [Plan.run_bind]
    cases (search searcher k a U R).run oracle with
    | none => rfl
    | some t => exact ih _ _

theorem children_cost (est : Subsets m × Subsets m → ℚ) (n : ℕ) (U R : Subsets m) :
    (children searcher k a oracle n U R).cost est ≤ 2*n := by
  induction n generalizing U R with
  | zero => exact le_rfl
  | succ n ih =>
    rw [children]
    split
    · exact Nat.zero_le _
    cases (search searcher k a U R).run oracle with
    | none => exact Nat.zero_le _
    | some t =>
      rw [Nat.mul_succ]
      exact Nat.succ_le_succ (Nat.succ_le_succ (ih _ _))

end ThinTrees.MoveSearch

namespace ThinTrees.PrizeAlgorithm
open Optimization Marginal MoveSearch Midpoint

variable {m b : ℕ} {O : Label m} {o : Oracles m} {p : QVector m} {ε : ℚ}

abbrev TestCall (m : ℕ) := (Label m × Label m) × GSQuery

namespace Parameters

variable (cfg : Parameters O)

def testOracle (x : TestCall m) := gsOracle (cfg.tests x.1.1 x.1.2) x.2

def potentialPlan (p : QVector m) (ε : ℚ) (s : Label m × Label m) :
    Plan (TestCall m) Bool ℚ :=
  ((gsOptimize cfg.M cfg.r (ε^2/(16*O.card))).tagQuery (Prod.mk s)).bind fun v =>
    .done (estimated p ε O (fun _ _ => v) s.1 s.2)

theorem potential_run (p : QVector m) (ε : ℚ) :
    (fun s => (cfg.potentialPlan p ε s).run cfg.testOracle) =
      Function.uncurry (estimated p ε O (estimate cfg.tests cfg.M cfg.r ε O)) := by
  funext s
  rw [potentialPlan,Plan.run_bind,Plan.run_tagQuery,Plan.run]
  change estimated p ε O (fun _ _ =>
    (gsOptimize _ _ _).run (gsOracle (cfg.tests s.1 s.2))) s.1 s.2 = _
  rw [gsOptimize_run]
  rfl

def numerical (searcher : MinPlan m) (k : ℕ) (a : State m) (p : QVector m)
    (ε : ℚ) (oracle : Label m → Bool) : Plan (TestCall m) Bool (Label m) :=
  (children searcher k a oracle O.card O ∅).translate (cfg.potentialPlan p ε)

variable (searcher : MinPlan m) (k : ℕ) (a : State m) (oracle : Label m → Bool)

theorem numerical_run (p : QVector m) (ε : ℚ) :
    (cfg.numerical searcher k a p ε oracle).run cfg.testOracle =
      (sign searcher k a (estimated p ε O (estimate cfg.tests cfg.M cfg.r ε O))
        O.card O ∅).run oracle := by
  rw [numerical,Plan.run_translate,cfg.potential_run,children_run]

def terminalPlan (O : Label m) (ε : ℚ) (R : Label m) :
    Plan (Label m × ℚ) (SDP.RationalVariables (↥O × Bool) ↥O) (Label m) :=
  .ask (R, ε^2/4) fun d =>
    .done (keep R (fun i => if hi : i ∈ O then d.d ⟨i,hi⟩ else 0) ε)

theorem numerical_eq (p : QVector m) (ε : ℚ) :
    let R := (cfg.numerical searcher k a p ε oracle).run cfg.testOracle
    (terminalPlan O ε R).run (Function.uncurry cfg.solve) =
      (cfg.plan searcher k a p ε).run oracle := by
  simp only [numerical_run, plan, Plan.run_bind]
  rfl

end Parameters

def halfTests (m b : ℕ) := 2*m*searches b

theorem halfTests_poly {m b : ℕ → ℕ} (hm : Time.Poly m) (hb : Time.Poly b) :
    Time.Poly (fun n => halfTests (m n) (b n)) :=
  ((Time.Poly.const 2).mul hm).mul (searches_poly.comp hb)

variable {cfg : Parameters O}

/-- Every numerical query made by the actual plan, including on an
arbitrary independence-answer sequence. -/
theorem Ready.solver_calls (h : Ready o p ε cfg b) (searcher : MinPlan m)
    (k : ℕ) (a : State m) (oracle : Label m → Bool) :
    let Q := cfg.numerical searcher k a p ε oracle
    let R := Q.run cfg.testOracle
    let D := Parameters.terminalPlan O ε R
    Q.cost cfg.testOracle ≤ halfTests O.card b ∧
    (∀ x ∈ Q.logQueries cfg.testOracle, SmallQuery b x.2) ∧
    D.cost (Function.uncurry cfg.solve) = 1 ∧
    (∀ x ∈ D.logQueries (Function.uncurry cfg.solve), Bits (b+b+4) x.2) ∧
    D.run (Function.uncurry cfg.solve) = (cfg.plan searcher k a p ε).run oracle := by
  intro Q R D
  refine ⟨?_,?_,rfl,?_,cfg.numerical_eq searcher k a oracle p ε⟩
  · refine (Plan.cost_translate _ _ _ (searches b) ?_).trans
      (Nat.mul_le_mul_right _ (children_cost searcher k a oracle _ _ _ _))
    intro s
    rw [Parameters.potentialPlan, Plan.cost_bind, Plan.cost_tagQuery, Plan.cost, add_zero]
    exact (gsOptimize_bounds h.threshold (cfg.tests s.1 s.2)).1
  · apply Plan.log_translate
    intro s x hx
    simp only [Parameters.potentialPlan,Plan.log_bind,Plan.logQueries,List.append_nil,
      Plan.log_tagQuery] at hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
    exact (gsOptimize_bounds h.threshold (cfg.tests s.1 s.2)).2.1 q hq
  · intro x hx
    simp only [D,Parameters.terminalPlan,Plan.logQueries,List.mem_singleton] at hx
    subst x
    exact h.terminal

/-- Sizes and numerical calls for Lemma 3.1, excluding the cost of
specifying a move. This also covers guesses larger than the number of
edges, with no hypothesis that the doubling algorithm issued the call. -/
theorem Oracles.binary_halving (o : Oracles m) {Λ : ℕ} {l : List (Ends m)}
    (hi : Inputs Λ O l p ε) (k : ℕ) (a : State m) :
    let b := levelInput p ε Λ
    ∃ cfg : Parameters O, Ready o p ε cfg b ∧
      ∀ oracle : Label m → Bool,
        let Q := cfg.numerical (o.searcher k) k a p ε oracle
        let D := Parameters.terminalPlan O ε (Q.run cfg.testOracle)
        Q.cost cfg.testOracle ≤ halfTests b b ∧
        (∀ x ∈ Q.logQueries cfg.testOracle, SmallQuery b x.2) ∧
        D.cost (Function.uncurry cfg.solve) = 1 ∧
        (∀ x ∈ D.logQueries (Function.uncurry cfg.solve), Bits (b+b+4) x.2) ∧
        D.run (Function.uncurry cfg.solve) = (o.run Λ k a O l p ε).run oracle := by
  intro b
  have s := level_size p ε Λ
  obtain ⟨cfg,he,hc⟩ := o.preparation s hi k a
  refine ⟨cfg,hc,fun oracle => ?_⟩
  rw [he]
  obtain ⟨hQ,hq,hD,hd,hout⟩ := hc.solver_calls (o.searcher k) k a oracle
  have hO : O.card ≤ b := (show O.card ≤ m by simpa using Finset.card_le_univ O).trans s.edges
  exact ⟨hQ.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hO)),hq,hD,hd,hout⟩

end ThinTrees.PrizeAlgorithm
