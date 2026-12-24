module

public import ThinTrees.ExecOuterLoop

@[expose] public section

/-! # A uniform polynomial-time face machine from subpacking proposals

The initial packing uses the floor capacities at scale 2m and the
rank-preserving transfer algorithm. Its machine generates and processes
the copies. Subsequent attempts are charged to a bounded iteration.
For a one-vertex graph the only tree is empty.
-/

namespace ThinTrees.Runtime.Outer
open Turing.MultiTapeTM Marginal FaceAlgorithm
open CostLP.IntegerCut.EK

variable (U : UniformProgram) (f : Next) {K : ℕ} {C : ℝ}

theorem single {m : ℕ} (G : Graph (0+1) m) (z : QVector m) (hz : real z ∈ G.poly) :
    ∃ T ∈ G.faceBases (real z), run U f (point G z) = maskOf T ∧ G.Thin C (real z) T := by
  have hf := G.mem_face hz
  rw [G.face_hull] at hf
  obtain ⟨_,T,hT,_⟩ := convexHull_nonempty_iff.mp ⟨_,hf⟩
  have he : T = ∅ := Finset.card_eq_zero.mp (Frame.tree_card G hT.1)
  subst T
  refine ⟨∅,hT,?_,fun s _ => ?_⟩
  · simp only [run,point,graph,ite_true,List.length_ofFn]
    apply List.ext_getElem (by simp [maskOf])
    intros
    simp [maskOf]
  have hh : G.cut s = ∅ := by
    ext e
    simp [Graph.cut,show G.src e = G.dst e from Fin.ext (by omega)]
  simp [hh]

theorem controller (hK : 1 ≤ K) (hC : 0 ≤ C) (hg : Good f K C) (hf : Fast f) :
    RunsInPolyTime encPoint encBits (run U f) ∧
      Reduction.FaceCorrect (FaceAlgorithm.constant K C) (run U f) := by
  refine ⟨run_time U f hf,?_⟩
  intro n m hn G z hz
  cases n with
  | zero => omega
  | succ n =>
    by_cases hv : 0 < n
    case neg =>
      obtain rfl : n = 0 := by omega
      exact single U f _ _ hz
    obtain ⟨a,ha,hf⟩ := attempt f hK hg hz hv
    obtain ⟨T,hT,hu⟩ := (InitialPacking.initial_packing U).2 G z hz
    let I : Input G z := ⟨InitialPacking.prepared G z hz,T,a⟩
    have hi : I.Valid K C := ⟨fun e => by rw [capacity_eq hz]; exact hu e,ha⟩
    obtain ⟨_,h₁,h₂⟩ := hi.correct hz hK hC
    refine ⟨I.run,h₁,?_,h₂⟩
    have hsize : (point G z).2.length = m := List.length_ofFn
    have hv' : (point G z).1.1 ≠ 1 := by change n+1 ≠ 1; omega
    rw [run,ite_eq_right hv',hT,hsize,Input.run]
    split
    · rename_i h
      exact loop_eq f a hf _ _ h T
    rename_i h
    obtain rfl : m = 0 := by omega
    simp [maskOf]

theorem face (hK : 1 ≤ K) (hC : 0 ≤ C) (hg : Good f K C) (hf : Fast f) :
    ∃ Cf : ℝ, 0 < Cf ∧ RunsInPolyTime encPoint encBits (run U f) ∧
      Reduction.FaceCorrect Cf (run U f) :=
  ⟨FaceAlgorithm.constant K C,constant_pos hK C,controller U f hK hC hg hf⟩

end ThinTrees.Runtime.Outer
