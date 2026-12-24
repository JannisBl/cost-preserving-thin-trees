module

public import ThinTrees.ExecOracleCompile
public import ThinTrees.ExecOracleDecision

@[expose] public section

/-! # The sign-decision loop as a deterministic oracle algorithm -/

namespace ThinTrees.ExecOracle
open ThinTrees.Runtime Runtime.Decision Marginal MoveSearch Turing.MultiTapeTM ComputableInPolyTime

def decisions (P : DenseLP.Machine) (o : Test) (x : Context) :=
  run P (check x.2.2.2.length o) x

theorem machine (P : DenseLP.Machine) :
    Machine (decisions P) encContext encBits (fun x => x.2.2.2.length) :=
  (run_time P).machine (snd encScores Rank.encFit).snd'.snd'.length_list'

theorem decisions_eq (P : DenseLP.Machine) {m : ℕ} {d : Scores} {est : Estimate m}
    {o : Test} {f : Label m → Bool} (pt : Point) (ho : ∀ I, o (maskOf I) = f I)
    (h : Good P d est) (k : ℕ) (a : Fin m → ℕ) (O : Label m) (hd : d.1.2 = maskOf O) :
    decisions P o (context pt d k a) =
      maskOf ((sign ((PrizeAlgorithm.libraryOracles m).searcher k) k a est O.card O ∅).run f) := by
  unfold decisions
  apply run_eq P pt _ h k a O hd
  intro I
  simp [context,ho]

end ThinTrees.ExecOracle
