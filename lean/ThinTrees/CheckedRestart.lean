module

public import ThinTrees.CheckedLoop

@[expose] public section

/-! # Restart on the two computed shores and prune only a complete history -/

noncomputable section
namespace ThinTrees.Refined.Proposal
open FaceAlgorithm
variable {n m t f : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
    {A : Refined T} {q : ℕ → ℕ}

structure Plan (T : Pack G x t) (fuel : ℕ) where
  attempts : List (Attempt T)
  splits : List (Split T)
  finish : Option (Finish T)
  starts : attempts.length ≤ fuel+1
  changes : splits.length ≤ fuel
  short : ∀ a ∈ attempts, a.visits.length ≤ rounds a.state.pool
  success : Favorable t → finish ≠ none

def last (u : Trial A (rounds A.pool)) (out : Option (Finish T))
    (hs : Favorable t → out ≠ none) : Plan T f :=
  ⟨[⟨A,u.log⟩],[],out,by simp,by simp,by
    intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact u.length,hs⟩

def prepend (u : Trial A (rounds A.pool)) (v : Prices A)
    (w : Fault A) (rest : Plan T f) : Plan T (f+1) :=
  ⟨⟨A,u.log⟩ :: rest.attempts,⟨A,v,w.index,w.left,w.right,w.cause⟩ :: rest.splits,
    rest.finish,Nat.succ_le_succ rest.starts,Nat.succ_le_succ rest.changes,by
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact u.length
      exact rest.short a ha,rest.success⟩

variable (D : CostLP.IntegerCut.Solver) (S : Solvers q) (lp : Site.Demand.Table.Solver)
    (hn : 0 < n) (h : Gate t)

/-- Fuel is just the maximum possible number of strict increases of q. -/
def restart (f : ℕ) (A : Refined T) (v : Prices A) (room : n ≤ A.q + f) : Plan T f := by
  let u := loop lp h (tails S A h.pos h.large) hn
  match he : u.result with
  | none => exact last u none (fun hf => (u.success hf he).elim)
  | some (.inr H) => exact last u (some ⟨A,v,H.val,H.property⟩) (by simp)
  | some (.inl w) =>
    let B := v.split D w.index (ranks S A w.index) w.cause h.pos h.large
    have hb := B.count
    have hs := B.state.size
    match f with
    | 0 => omega
    | k+1 => exact prepend u v w (restart k B.state B.prices (by omega))
termination_by f

def start (T : Pack G x t) : Plan T n :=
  restart D S lp hn h n (initial D T hn h.pos) (initialPrices D T hn h.pos) (by omega)

def Plan.value (u : Plan T f) : Option (Candidate T width) := do
  let a ← u.finish
  let C ← pruneHistory a.state hn h.pos a.history a.valid a.prices (ranks S a.state)
  if t ≤ 2*C.b then some C else none

theorem Plan.value_spec (u : Plan T f) (hf : Favorable t) :
    ∃ C, u.value S hn h = some C ∧ (t:ℝ) - 205*(t:ℝ)^(7/8:ℝ) ≤ C.b := by
  obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp (u.success hf)
  obtain ⟨C,hc,hl⟩ := pruneHistory_spec a.state hn h.pos a.history a.valid a.prices
    (ranks S a.state) hf.prune
  have hh : t ≤ 2*C.b := by
    have ht : (0:ℝ) ≤ t := Nat.cast_nonneg _
    exact_mod_cast (show (t:ℝ) ≤ 2*C.b by
      linarith only [ht,hl,(rate_bounds h.pos).2.2.2.2,mul_le_mul_of_nonneg_right hf.prune ht])
  exact ⟨C,by simp [value,ha,hc,hh],hl⟩

end ThinTrees.Refined.Proposal
