module

public import ThinTrees.ExecSearchTrial
public import ThinTrees.ExecOracleGreedy

@[expose] public section

/-! # Doubling search with a greedy fallback

The loop keeps at most one mask. Once a trial passes the test the
remaining loop iterations leave the mask unchanged, without executing
any further trials. Greedy maximization is reached only if the entire
list of guesses fails. -/

namespace ThinTrees.Runtime.ExecSearch
open Turing.MultiTapeTM ComputableInPolyTime
open Marginal PrizeAlgorithm Finset ExecOracle

abbrev Task := Job × Word
abbrev encTask := encProd encJob encBits
abbrev Answer := Bool × Word
abbrev encAnswer := encProd encBool encBits

def record (x : Job) (w : Word) : Answer :=
  if pass x w then (true,w.take x.1.2.length) else (false,[])

def probe (inc : Increment) (o : Test) (x : Task) (a : Answer) (i : ℕ) : Answer :=
  if a.1 then a else record x.1 (trial inc o (x.1,x.2,i))

def scan (inc : Increment) (o : Test) (x : Task) :=
  (List.range (Nat.clog 2 x.1.1.2.length + 1)).foldl (probe inc o x) (false,[])

def choose (o : Test) (q : Job) (a : Answer) :=
  if a.1 then a.2 else fallback o q.1

def solve (inc : Increment) (o : Test) (x : Task) :=
  choose o x.1 (scan inc o x)

theorem record_time : ComputableInPolyTime (fun p => record p.1 p.2)
    (encProd encJob encBits) encAnswer := by
  have h := (fst encJob encBits).fst'.snd'.length_list'
  exact pass_time.ite ((const true).prod (bitsTakeWithInput (snd _ _) h)) (const (false,[]))

variable {inc : Increment}

theorem probe_time (hi : Relative inc encRequest encBits) :
    Relative (fun o (p : (Task × Answer) × ℕ) => probe inc o p.1.1 p.1.2 p.2)
      (encProd (encProd encTask encAnswer) encUnary) encAnswer := by
  have h := fst (encProd encTask encAnswer) encUnary
  have hx := h.fst'
  have ht := (trial_time hi).pre (hx.fst'.prod (hx.snd'.prod (snd _ _)))
  have hr := ((Relative.pure hx.fst').prod ht).post record_time
  exact Relative.branch h.snd'.fst' (.pure h.snd') hr

lemma probe_length (inc : Increment) (o : Test) (x : Task) (l : List ℕ) :
    (l.foldl (probe inc o x) (false,[])).2.length ≤ x.1.1.2.length := by
  induction l using List.reverseRecOn with
  | nil => exact Nat.zero_le _
  | append_singleton l i ih =>
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
    unfold probe
    split
    · exact ih
    unfold record
    split
    · exact List.length_take_le _ _
    · exact Nat.zero_le _

theorem scan_time (hi : Relative inc encRequest encBits) :
    Relative (scan inc) encTask encAnswer := by
  have hn := (fst encJob encBits).fst'.snd'.length_list'
  have hl := range.comp (unary_succ.comp ((unary_clog_const 2).comp hn))
  have hb := (PolyBounded.const 3).add hn.polyBounded
  refine Relative.foldWith (step := probe inc) hl (const (false,[])) (probe_time hi) hb ?_
  intro o x i _
  simp only [encAnswer,length_encProd,encBool_apply,List.length_singleton,encBits_apply]
  exact Nat.add_le_add_left (probe_length inc o x _) _

theorem choose_time :
    Relative (fun o (p : Job × Answer) => choose o p.1 p.2)
      (encProd encJob encAnswer) encBits := by
  have h := snd encJob encAnswer
  exact Relative.branch h.fst' (.pure h.snd') (fallback_time.pre (fst encJob encAnswer).fst')

theorem solve_time (hi : Relative inc encRequest encBits) :
    Relative (solve inc) encTask encBits :=
  choose_time.comp ((Relative.pure (fst encJob encBits)).prod (scan_time hi))

lemma accepted (inc : Increment) (o : Test) (x : Task) (l : List ℕ) (w : Word) :
    l.foldl (probe inc o x) (true,w) = (true,w) := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact ih

variable {Λ n m : ℕ} {A : ∀ m, Half m Λ} {G : Graph (n+1) m}
  {T : Label m} {η : ℚ} {k : ℕ}

theorem solve_eq (hi : Implements A inc) (hw : ∀ v, v ∈ walk G T)
    (he : 0 < η) (hk : η⁻¹ ≤ (k:ℚ)) (d p : QVector m) (o : Test) :
    solve inc o (((point G d,List.ofFn p),η,k),maskOf T) =
      maskOf ((search (fun i : ℕ => (A m).trial G (walk G T) p d η (2^i))
        (accepts p d η) (greedyPlan p m univ ∅) 0 (Nat.clog 2 m + 1)).run
        (fun I => o (maskOf I))) := by
  let q : Job := ((point G d,List.ofFn p),η,k)
  let x : Task := (q,maskOf T)
  let tests := fun i : ℕ => (A m).trial G (walk G T) p d η (2^i)
  let oracle := fun I : Label m => o (maskOf I)
  let back := greedyPlan p m univ ∅
  have aux (i j : ℕ) :
      choose o q ((List.range' i j).foldl (probe inc o x) (false,[])) =
        maskOf ((search tests (accepts p d η) back i j).run oracle) := by
    induction j generalizing i with
    | zero =>
      simp only [List.range'_zero,List.foldl_nil,choose,Bool.false_eq_true,↓reduceIte,search]
      exact fallback_eq o (point G d) p
    | succ j ih =>
      have htrial : trial inc o (x.1,x.2,i) = maskOf ((tests i).run oracle) :=
        trial_eq hi hw he hk d p o i
      have hpass (s : Label m) : pass x.1 (maskOf s) = accepts p d η s := pass_eq G d p η k s
      have htake (s : Label m) : (maskOf s).take x.1.1.2.length = maskOf s := by
        simp [x,q,mask_length]
      rw [search,MoveSearch.Plan.run_bind,List.range'_succ,List.foldl_cons]
      simp only [probe,Bool.false_eq_true,↓reduceIte,htrial,record,hpass,htake]
      split
      · rw [accepted]
        rfl
      exact ih (i+1)
  rw [solve,scan,List.length_ofFn,List.range_eq_range']
  exact aux 0 _

end ThinTrees.Runtime.ExecSearch
