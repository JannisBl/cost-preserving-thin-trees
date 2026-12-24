module

public import ThinTrees.ExecSitesLoop

@[expose] public section

/-! # Correctness of the encoded family of auxiliary-form attempts

At each split the site count increases by one and remains at most n.
A complete panel history is pruned once. The asymptotic threshold is
used solely to prove success of the explicit integer guards. -/

namespace ThinTrees.Runtime.ExecSites
open Marginal Refined FaceAlgorithm CostLP.IntegerCut CostLP.IntegerCut.EK
open Deletion.Visit (stopped found)
open Deletion.Round (ids)

variable {n m t : ℕ} {G : Graph (n+1) m} {z : QVector m} {T : Pack G (real z) t}

def Outcome (T : Pack G (real z) t) (out : Option Signed) : Prop :=
  (out = none ∧ ¬ Favorable t) ∨ ∃ C : Candidate T Refined.width,
    out = some (signed C.Q C.L) ∧ t ≤ 2*C.b ∧
    (Favorable t → (t:ℝ)-205*(t:ℝ)^(7/8:ℝ) ≤ C.b)

theorem prune_spec (A : Refined T) (v : Prices A) (hn : 0 < n) (h : Gate t)
    (H : History A.pool) (hv : ValidHistory H (rounds A.pool)) :
    Outcome T (prune (done A v H)) := by
  have hlarge (hf : Favorable t) : 1 ≤ v.count hn ∧ t ≤ 2*v.count hn := by
    refine ⟨v.count_pos hn h.pos hf.prune,?_⟩
    have ht : (0:ℝ) ≤ t := Nat.cast_nonneg _
    exact_mod_cast (show (t:ℝ) ≤ 2*v.count hn by
      linarith only [ht,v.count_lower hn h.pos,(rate_bounds h.pos).2.2.2.2,
        mul_le_mul_of_nonneg_right hf.prune ht])
  have he : prune (done A v H) =
      if 1 ≤ v.count hn ∧ t ≤ 2*v.count hn then some (prepare (done A v H)) else none := by
    simp only [prune,done,count_eq A v hn h.pos]
  rw [he]
  split
  · rename_i hb
    let C := pruned A hn h.pos H hv v (solvers A) hb.1
    exact Or.inr ⟨C,congrArg some (prepare_eq A v hn h.pos H hv hb.1),hb.2,
      fun _ => v.count_lower hn h.pos⟩
  rename_i hb
  exact Or.inl ⟨rfl,fun hf => hb (hlarge hf)⟩

variable (U : UniformProgram) {run : Trial → Report}

lemma fixed (p : Input) (l : List Cell) (r : Report) (k : ℕ) :
    (tick U run p)^[k] (true,l,r) = (true,l,r) :=
  Function.iterate_fixed (by simp [tick]) k

theorem restart_spec (hr : Good run) (hz : real z ∈ G.poly) (hn : 0 < n)
    (h : Gate t) (k : ℕ) (A : Refined T) (v : Prices A) (room : n ≤ A.q+k) :
    let p := (point G z,Face.trees T)
    Outcome T (finish p ((tick U run p)^[k+1] (fresh (family A v)))) := by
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
      have hd : (trial p (family A v),r) = done A v H := by
        rw [ht]; exact Prod.ext rfl (Prod.ext he hr')
      have hfinal : finish p (true,family A v,r) = prune (done A v H) := by
        simp only [finish,he,List.isEmpty_nil,Bool.and_self,ite_true,hd]
      rw [hfinal]
      exact prune_spec A v hn h H hv
    · have hh : update U x r = (true,family A v,r) := by
        simp only [update,he,stopped,List.headD_cons,Bool.false_eq_true,ite_false]; rfl
      rw [hh,fixed]
      exact Or.inl ⟨by simp [finish,he,stopped],hf⟩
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

theorem generate_spec (hr : Good run) (hz : real z ∈ G.poly) (hn : 0 < n) (T : Pack G (real z) t) :
    let out := generate U run (point G z,Face.trees T)
    (out = none ∧ ¬ Favorable t) ∨ ∃ C : Candidate T Refined.width,
      out = some (signed C.Q C.L) ∧ t ≤ 2*C.b ∧
      (Favorable t → (t:ℝ)-205*(t:ℝ)^(7/8:ℝ) ≤ C.b) := by
  change Outcome T (generate U run (point G z,Face.trees T))
  rw [generate,Face.trees_length]
  split
  · rename_i he
    have h := (gate_iff t).mp he
    obtain ⟨A,v,hv⟩ := initial_eq U T hn h.pos
    rw [scan,hv,vertices_point G z (order_bound hz)]
    exact restart_spec U hr hz hn h n A v (by omega)
  rename_i he
  exact Or.inl ⟨rfl,fun hf => he ((gate_iff t).mpr hf.gate)⟩

end ThinTrees.Runtime.ExecSites
