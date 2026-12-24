module

public import ThinTrees.ExecSites

@[expose] public section

/-! # Reading the decomposition and history of a successful trial

Follow each reported split. A recorded failure is impossible above
the threshold. A successful history supplies the actual quotients,
the strength data, the rational mean, and all pruning penalties. -/

namespace ThinTrees.Runtime.ExecAuxiliary
open Marginal Refined FaceAlgorithm CostLP.IntegerCut CostLP.IntegerCut.EK
open Deletion.Visit (found)
open ExecSites

variable {n m t : ℕ} {G : Graph (n+1) m} {z : QVector m} {T : Pack G (real z) t}
  (U : UniformProgram) {run : Trial → Report}

theorem trace (hr : Good run) (hz : real z ∈ G.poly) (hn : 0 < n)
    (hfav : Favorable t) (k : ℕ) (A : Refined T) (v : Prices A) (room : n ≤ A.q+k) :
    let p := (point G z,Face.trees T)
    ∃ (B : Refined T) (w : Prices B) (H : History B.pool),
      ValidHistory H (rounds B.pool) ∧
      (tick U run p)^[k+1] (fresh (family A v)) = (true,family B w,(done B w H).2) := by
  have h := hfav.gate
  induction k using Nat.strong_induction_on generalizing A with
  | ind k ih =>
    intro p
    let x := (point G z,t,family A v,Face.trees T)
    let r := run x
    have ht : trial p (family A v) = x := by simp only [trial,p,x,Face.trees_length]
    have hstep : tick U run p (fresh (family A v)) = update U x r := by
      have hl := family_le A v hz
      simp only [tick,fresh,Bool.false_or,process,ht,r]
      exact ite_eq_right (fun hh => (not_lt.mpr hl) (of_decide_eq_true hh))
    have hs : Sound A r := hr A v hn h hz
    rw [Function.iterate_succ_apply,hstep]
    rcases hs with ⟨he,H,hv,hr'⟩|⟨he,hf⟩|⟨i,u,w,he,huw⟩
    · have hh : update U x r = (true,family A v,r) := by
        simp only [update,he,List.headD_nil]
        rfl
      rw [hh,fixed]
      exact ⟨A,v,H,hv,Prod.ext rfl (Prod.ext rfl (Prod.ext he hr'))⟩
    · exact (hf hfav).elim
    · let o := Deletion.Partition.optimizer (A.site i).ne t
      let B := v.split edmondsKarp i o huw h.pos h.large
      have hh : update U x r = fresh (family B.state B.prices) := by
        simp only [update,he,found,List.headD_cons,ite_true]
        exact congrArg fresh (changeAt_eq U A v i hz o rfl huw h)
      rw [hh]
      have hb := B.count
      have hl := B.state.size
      cases k with
      | zero => omega
      | succ k => exact ih k (by omega) B.state B.prices (by omega)

theorem scan_spec (hr : Good run) (hz : real z ∈ G.poly) (hn : 0 < n)
    (hfav : Favorable t) (T : Pack G (real z) t) :
    ∃ (A : Refined T) (v : Prices A) (H : History A.pool),
      ValidHistory H (rounds A.pool) ∧
      scan U run (point G z,Face.trees T) = (true,family A v,(done A v H).2) := by
  obtain ⟨A,v,he⟩ := initial_eq U T hn hfav.gate.pos
  rw [ExecSites.scan,he,vertices_point G z (order_bound hz)]
  exact trace U hr hz hn hfav n A v (by omega)

theorem generate_eq (A : Refined T) (v : Prices A) (hn : 0 < n)
    (hfav : Favorable t) (H : History A.pool) (hv : ValidHistory H (rounds A.pool))
    (hs : scan U run (point G z,Face.trees T) = (true,family A v,(done A v H).2)) :
    let ht := hfav.gate.pos
    let hb := v.count_pos hn ht hfav.prune
    let C := pruned A hn ht H hv v (solvers A) hb
    generate U run (point G z,Face.trees T) = some (signed C.Q C.L) ∧ t ≤ 2*C.b := by
  intro ht hb C
  have hh : t ≤ 2*v.count hn := by
    have h : (0:ℝ) ≤ t := Nat.cast_nonneg _
    exact_mod_cast (show (t:ℝ) ≤ 2*v.count hn by
      linarith only [h,v.count_lower hn ht,(rate_bounds ht).2.2.2.2,
        mul_le_mul_of_nonneg_right hfav.prune h])
  refine ⟨?_,hh⟩
  have hd : (trial (point G z,Face.trees T) (family A v),(done A v H).2) = done A v H := by
    simp only [trial,Face.trees_length,done]
  rw [generate,Face.trees_length,ite_eq_left ((gate_iff _).mpr hfav.gate),hs]
  change (if true then prune (trial (point G z,Face.trees T) (family A v),(done A v H).2)
    else none) = _
  rw [ite_eq_left (by trivial),hd]
  have he : prune (done A v H) = some (prepare (done A v H)) := by
    simp only [prune,done,count_eq A v hn ht,ite_eq_left (And.intro hb hh)]
  rw [he]
  exact congrArg some (prepare_eq A v hn ht H hv hb)

end ThinTrees.Runtime.ExecAuxiliary
