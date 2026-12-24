module

public import ThinTrees.ExecOracleRank

@[expose] public section

/-! # Exhaustive pair search in the free-coordinate order -/

namespace ThinTrees.ExecOracle
open ThinTrees.Runtime Runtime.Rank Turing.MultiTapeTM ComputableInPolyTime
open Marginal MoveSearch

def pass (o : Test) (p : State) (t : Choice) :=
  feasible o (child p t false) && feasible o (child p t true)

def find (o : Test) (p : State) := (pairs p.2.1).find? (pass o p)

theorem pass_time : Relative (fun o (p : State × Choice) => pass o p.1 p.2) encStep encBool :=
  ((feasible_time.pre (child_time false)).prod
    (feasible_time.pre (child_time true))).post bool_and

theorem find_time : Relative find encState (encSilentOption encChoice) :=
  Relative.findWithInput (test := pass)
    (pairs_time.comp (snd encFit (encProd encBits encBits)).fst') pass_time

variable {m : ℕ} {o : Test} {f : Label m → Bool} (h : ∀ I, o (maskOf I) = f I)
  (pt : Point) (k : ℕ) (a : Fin m → ℕ) (O R : Label m)
include h

lemma pass_eq (t : Trial m) :
    pass o ((pt,k,List.ofFn a),maskOf O,maskOf R) (choice t) =
      (MoveSearch.test (SFM.minimize m (2*k*m).size) k a O R t).run f := by
  by_cases he : t.1 = t.2 <;>
    simp only [pass,child,fixed,choice,Fin.val_inj,he,Runtime.Forest.erase_eq,
      Augmentation.proposal_mask,weights_eq,feasible_eq h,test,Plan.run_bind,
      Plan.run,left,right,rest,Bool.false_eq_true,↓reduceIte]

lemma scan_eq (l : List (Trial m)) :
    (l.map choice).find? (pass o ((pt,k,List.ofFn a),maskOf O,maskOf R)) = Option.map choice
      ((scan (MoveSearch.test (SFM.minimize m (2*k*m).size) k a O R) l).run f) := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    simp only [List.map_cons,List.find?_cons,pass_eq h,scan,Plan.run_bind]
    split
    · rename_i hh; rw [ite_eq_left hh]; rfl
    · rename_i hh; rw [ite_eq_right (Bool.eq_false_iff.mp hh)]; exact ih

theorem find_eq :
    find o ((pt,k,List.ofFn a),maskOf O,maskOf R) = Option.map choice
      ((search (SFM.minimize m (2*k*m).size) k a O R).run f) := by
  rw [find,pairs_eq,search]
  exact scan_eq h pt k a O R _

end ThinTrees.ExecOracle
