module

public import ThinTrees.RuntimeFace

@[expose] public section

/-! # Deterministic halving from a certified proposal machine

The large-packing bound is used only in the proof. The machine tries
a proposal while two trees remain and tests both size inequalities.
A failed trial makes the current first tree final.
-/

namespace ThinTrees.Runtime.Outer
open Turing.MultiTapeTM ComputableInPolyTime Marginal
open CostLP.IntegerCut.EK
open Face (Trees encTrees State encState trees choose)

abbrev Next := Point × Trees → Trees

def Progress {n m t : ℕ} {G : Graph (n+1) m} {z : QVector m}
    {T : Pack G (real z) t} (C : ℝ) (V : Pack.Subpacking T) : Prop :=
  ∃ u : ℝ, 0 < V.r ∧ 2*V.r ≤ t ∧ 0 ≤ u ∧ u ≤ 1/4 ∧ u ≤ C * rate t ∧
    (1/2-u) * t ≤ V.r ∧ ∀ s, V.pack.load s ≤ (1/2+u) * T.load s

def Good (f : Next) (K : ℕ) (C : ℝ) : Prop :=
  ∀ {n m t : ℕ} {G : Graph (n+1) m} {z : QVector m},
    real z ∈ G.poly → 0 < n → 1 < t → ∀ T : Pack G (real z) t,
    (f (point G z,trees T) = [] ∧ t ≤ K) ∨
      ∃ V : Pack.Subpacking T, f (point G z,trees T) = trees V.pack ∧ (K < t → Progress C V)

def Fast (f : Next) := ComputableInPolyTime f (encProd encPoint encTrees) encTrees

variable (U : UniformProgram) (f : Next)

def step (p : Point) (s : State) :=
  if s.1 || decide (s.2.length ≤ 1) then (true,s.2)
  else choose s.2 (f (p,s.2))

def run (p : Point) :=
  if p.1.1 = 1 then List.replicate p.2.length false
  else ((step f p)^[Nat.log 2 p.2.length] (false,InitialPacking.run U p)).2.headD []

theorem step_time (hf : Fast f) :
    ComputableInPolyTime (fun x => step f x.1 x.2)
    (encProd encPoint encState) encState := by
  have hx := fst encPoint encState
  have hs := snd encPoint encState
  have hh := bool_or' hs.fst' (unary_le' hs.snd'.length_list' (const 1))
  have hr := ComputableInPolyTime.comp hf (hx.prod hs.snd')
  exact hh.ite ((const true).prod hs.snd') (Face.choose_time.comp (hs.snd'.prod hr))

theorem step_le (p : Point) (s : State) :
    (encState (step f p s)).length ≤ (encState s).length := by
  have h (x : State) : (encState x).length = 2*1+1+(encTrees x.2).length := by
    rw [encState,length_encProd]
    cases x.1 <;> rfl
  rw [h,h,step]
  split
  · exact le_rfl
  unfold choose
  split
  · rename_i hh; exact Nat.add_le_add_left hh.2.2.2 _
  exact le_rfl

theorem run_time (hf : Fast f) : RunsInPolyTime encPoint encBits (run U f) := by
  have hm := (snd encGraphData (encList encRat)).length_list'
  have hn := unary_log_two.comp hm
  have hi := (const (encOut := encBool) false).prod (InitialPacking.run_time U)
  have h := iterateWith_of_bounded_growth (step := step f) id' hn hi
    (step_time f hf) (.const 0) (step_le f)
  exact runs_iff.mpr (ite_decide ((fst encGraphData (encList encRat)).fst'.decide_eq' (const 1))
    ((bitsReplicate false).comp hm) ((headD []).comp h.snd'))

end ThinTrees.Runtime.Outer
