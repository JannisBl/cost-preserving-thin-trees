module

public import ThinTrees.TerminalSize
public import ThinTrees.OptTimeBisection

@[expose] public section

/-! # Ellipsoid oracle calls including recomputation

Each requested center starts again at the initial ellipsoid. Within
one prefix the previous state is bound once and used for both the
query and the update. The final scan asks the oracle again at every
center. The resulting query tree retains all duplicate requests.
-/

noncomputable section
namespace ThinTrees.EllipsoidTrace
open SmoothedSDP.Ellipsoid Midpoint.SDP.Ellipsoid MoveSearch Matrix

abbrev Tree (I X : Type) := Plan (I → ℚ) (Option (I → ℚ)) X

variable {I : Type} [Fintype I] [DecidableEq I]
    (o : Threshold.Oracle I) (p : I → ℚ) (B : ℕ)

def replay : ℕ → Tree I (State I)
  | 0 => .done (initial I B)
  | i+1 => (replay i).bind fun s =>
      .ask s.z fun a => .done (update B s (a.getD p))

theorem replay_spec (i : ℕ) :
    (replay p B i).run o = run B (direction o p) i ∧
      (replay p B i).cost o = i := by
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    simp only [replay,Plan.run_bind,Plan.cost_bind,Plan.run,Plan.cost,
      ih.1,ih.2,run,direction]
    constructor <;> trivial

abbrev count (I : Type) [Fintype I] (B : ℕ) := steps (Fintype.card I) B + 1

def centers : List (Fin (count I B)) → Tree I (List (I → ℚ))
  | [] => .done []
  | i :: is => (replay p B i.val).bind fun s =>
      (centers is).bind fun xs => .done (s.z :: xs)

theorem centers_spec (is : List (Fin (count I B))) :
    (centers p B is).run o = is.map (queries B (direction o p)) ∧
      (centers p B is).cost o = (is.map Fin.val).sum ∧
      (centers p B is).cost o ≤ is.length * steps (Fintype.card I) B := by
  induction is with
  | nil => simp [centers,Plan.cost,Plan.run]
  | cons i is ih =>
    simp only [centers,Plan.run_bind,Plan.cost_bind,Plan.run,Plan.cost,
      (replay_spec o p B i.val).1,(replay_spec o p B i.val).2,ih.1,
      add_zero,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    refine ⟨rfl,congrArg (i.val + ·) ih.2.1,?_⟩
    rw [Nat.add_comm]
    exact Nat.add_le_add ih.2.2 (Nat.le_of_lt_succ i.isLt)

def inspect {X : Type} (f : (I → ℚ) → Bool → X → X) (y : X) :
    List (I → ℚ) → Tree I X
  | [] => .done y
  | x :: xs => (inspect f y xs).bind fun z =>
      .ask x fun a => .done (f x a.isNone z)

omit [Fintype I] [DecidableEq I] in
theorem inspect_cost {X : Type} (f : (I → ℚ) → Bool → X → X) (y : X)
    (xs : List (I → ℚ)) : (inspect f y xs).cost o = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [inspect,Plan.cost,ih]

def plan {X : Type} (f : (I → ℚ) → Bool → X → X) (y : X) :=
  (centers p B (List.finRange (count I B))).bind (inspect f y)

theorem plan_run {X : Type} (f : (I → ℚ) → Bool → X → X) (y : X) :
    (plan p B f y).run o =
      (inspect f y (List.ofFn (queries B (direction o p)))).run o := by
  rw [plan,Plan.run_bind,(centers_spec o p B _).1,List.ofFn_eq_map]

theorem plan_count {X : Type} (f : (I → ℚ) → Bool → X → X) (y : X) :
    ((plan p B f y).logQueries o).length =
      ((List.finRange (count I B)).map Fin.val).sum + count I B ∧
    ((plan p B f y).logQueries o).length ≤ count I B ^ 2 := by
  have hs := centers_spec o p B (List.finRange (count I B))
  simp only [Plan.log_length,plan,Plan.cost_bind,inspect_cost,hs.1,
    List.length_map,List.length_finRange]
  refine ⟨congrArg (· + count I B) hs.2.1,?_⟩
  have h := hs.2.2
  rw [List.length_finRange] at h
  rw [sq]
  change _ ≤ count I B * (steps (Fintype.card I) B + 1)
  rw [Nat.mul_succ]
  exact Nat.add_le_add_right h _

def cheaper (x : I → ℚ) (ok : Bool) (y : I → ℚ) :=
  if ok && decide (p ⬝ᵥ x < p ⬝ᵥ y) then x else y

def terminal (start : I → ℚ) := plan p B (cheaper p) start

theorem terminal_run (start : I → ℚ) :
    (terminal p B start).run o = minimize o p B start := by
  rw [terminal,plan_run,minimize]
  generalize List.ofFn _ = xs
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [inspect,Plan.run_bind,Plan.run,ih,cheaper,best]

def terminalBound (s : ℕ) := queryBound s ^ 2

theorem terminalBound_poly : Time.Poly terminalBound := queryBound_poly.pow 2

theorem terminal_calls {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (o : Threshold.Oracle (K V E)) (p start : K V E → ℚ) (c δ : ℚ) :
    ((terminal p (exponent V E c δ) start).logQueries o).length ≤
      terminalBound (size V E c δ) :=
  (plan_count o p _ (cheaper p) start).2.trans
    (Nat.pow_le_pow_left (query_le V E c δ) 2)

def threshold (I : Type) [Fintype I] [DecidableEq I] (B : ℕ) :=
  plan (0 : I → ℚ) B (fun _ ok z => ok || z) false

theorem threshold_run : (threshold I B).run o = Threshold.test o B := by
  rw [threshold,plan_run]
  have h (xs : List (I → ℚ)) :
      (inspect (fun _ ok z => ok || z) false xs).run o = true ↔
        ∃ x ∈ xs, o x = none := by
    induction xs with
    | nil => simp [inspect,Plan.run]
    | cons x xs ih => simp [inspect,Plan.run,ih]
  apply Bool.eq_iff_iff.mpr
  rw [h,Threshold.test,decide_eq_true_eq]
  constructor
  · rintro ⟨x,hx,ho⟩
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact ⟨i,ho⟩
  rintro ⟨i,hi⟩
  exact ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,hi⟩

theorem threshold_calls : ((threshold I B).logQueries o).length ≤ count I B ^ 2 :=
  (plan_count o 0 B _ false).2

theorem thresholdBound_poly :
    Time.Poly (fun s => (steps s (Threshold.bound s) + 1)^2) := Threshold.calls_poly.pow 2

theorem threshold_bound {s : ℕ} (ε r : ℚ) (hd : Fintype.card I ≤ s)
    (he : Threshold.width ε ≤ s) (hr : Threshold.width r ≤ s) :
    ((threshold I (Threshold.precision ε r (Fintype.card I))).logQueries o).length ≤
      (steps s (Threshold.bound s) + 1)^2 := by
  apply le_trans (threshold_calls o _)
  have hp : Threshold.precision ε r (Fintype.card I) ≤ Threshold.bound s := by
    unfold Threshold.precision Threshold.bound
    omega
  unfold count steps periods height
  gcongr

end ThinTrees.EllipsoidTrace
