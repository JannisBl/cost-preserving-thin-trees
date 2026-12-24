module

public import ThinTrees.RuntimeCutLeaves
public import ThinTrees.RuntimeBounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration

@[expose] public section

/-! # A depth-first traversal on ordinary lists

Each pending subproblem carries its own mask of inherited edge labels.
The growth guard lets the machine halt in polynomial time even on
malformed inputs. The proof for valid subproblems shows that the guard
never rejects a step of the prescribed algorithm.
-/

namespace ThinTrees.Runtime.TightSearch
open Turing.MultiTapeTM ComputableInPolyTime
open CostLP CostLP.IntegerCut.EK Marginal Finset

abbrev Pending := Point × List Bool
abbrev Stack := List Pending × List Leaf
abbrev encStack := encProd (encList encPair) encLeaves

def start (z : Point) : Stack := ([(z,List.replicate z.2.length true)],[])

def fallback : Pending := (((0,[]),[]),[])

def descend (p : Pending) (s : List Bool) (b : Bool) : Pending :=
  let a := edges p.1 s
  (child b p.1 s,p.2.zipWith (· && ·) (if b then a else other a))

variable (U : UniformProgram)

def raw (q : Stack) : Stack :=
  if q.1.isEmpty then q else
  let p := q.1.headD fallback
  let s := select U p.1
  if s.isEmpty then
    (q.1.tail,q.2 ++ [(p.1.1,p.2,zeros p.1)])
  else
    (descend p s true :: descend p s false :: q.1.tail,q.2)

def step (limit : ℕ) (q : Stack) : Stack :=
  let r := raw U q
  if (encStack r).length ≤ (encStack q).length + limit then r else q

theorem start_time : ComputableInPolyTime start encPoint encStack := by
  have h := (bitsReplicate true).comp (length_list' (snd encGraphData (encList encRat)))
  exact (cons' (id'.prod h) (const [])).prod (const [])

theorem descend_time {α : Type} {ei : α ↪ List Bool} {p : α → Pending} {s : α → List Bool}
    (hp : ComputableInPolyTime p ei encPair) (hs : ComputableInPolyTime s ei encBits)
    (b : Bool) :
    ComputableInPolyTime (fun x => descend (p x) (s x) b) ei encPair := by
  have h := hp.fst'.prod hs
  have ha := edges_time.comp h
  refine ((child_time b).comp h).prod (bitsZipWithInput (· && ·) hp.snd' ?_)
  cases b
  · exact other_time.comp ha
  · exact ha

theorem raw_time : ComputableInPolyTime (raw U) encStack encStack := by
  have hl := fst (encList encPair) encLeaves
  have hr := snd (encList encPair) encLeaves
  have hp := (headD fallback (encA := encPair)).comp hl
  have hs := (select_time U).comp hp.fst'
  have ht := (tail (encA := encPair)).comp hl
  have hout := hp.fst'.fst'.prod (hp.snd'.prod (zeros_time.comp hp.fst'))
  have hdone := ht.prod (listAppend' hr (cons' hout (const [])))
  have hsplit := (cons' (descend_time hp hs true) (cons' (descend_time hp hs false) ht)).prod hr
  exact ((listIsEmpty (encA := encPair)).comp hl).ite id'
    (((listIsEmpty (encA := encBool)).comp hs).ite hdone hsplit)

theorem step_time : ComputableInPolyTime (fun p : ℕ × Stack => step U p.1 p.2)
    (encProd encUnary encStack) encStack := by
  have hq := snd encUnary encStack
  have hr := (raw_time U).comp hq
  have len := encoding_length encStack
  exact ite_decide (unary_le' (len.comp hr)
    (unary_add' (len.comp hq) (fst encUnary encStack))) hr hq

theorem traverse_time {limit count : Point → ℕ}
    (hl : ComputableInPolyTime limit encPoint encUnary)
    (hc : ComputableInPolyTime count encPoint encUnary) :
    ComputableInPolyTime (fun z => ((step U (limit z))^[count z] (start z)).2)
      encPoint encLeaves := by
  refine (iterateWith_of_bounded_growth (step := step U) hl hc start_time
    (step_time U) hl.polyBounded ?_).snd'
  intro x q
  unfold step
  dsimp only
  split
  · assumption
  · exact Nat.le_add_right _ _

theorem step_nil (h : ℕ) (acc : List Leaf) : step U h ([],acc) = ([],acc) := by
  simp [step,raw]

theorem step_of_size {q r : Stack} {h : ℕ} (he : raw U q = r)
    (hs : (encStack r).length ≤ (encStack q).length + h) : step U h q = r := by
  simp only [step,he,ite_eq_left hs]

variable {n m : ℕ}

lemma mask_and (D A : Label m) :
    (maskOf D).zipWith (· && ·) (maskOf A) = maskOf (D ∩ A) := by
  apply List.ext_getElem (by simp)
  intros
  simp [maskOf]

theorem start_point (G : Graph n m) (x : QVector m) :
    start (point G x) = ([(point G x,maskOf (univ : Label m))],[]) := by
  simp [start,point,maskOf,List.ofFn_const]

variable (G : Graph n m) (x : QVector m) (D : Label m)
    (ps : List Pending) (acc : List Leaf)

theorem raw_leaf (hn : n ≤ m+1) (he : ¬ ((oracle m).candidates G x).Nonempty) :
    raw U ((point G x,maskOf D)::ps,acc) =
      (ps, acc ++ [(graph G,maskOf D,maskOf (univ.filter fun e => x e = 0))]) := by
  simp only [raw,List.isEmpty_cons,Bool.false_eq_true,ite_false,List.headD_cons,
    select_empty U G x hn he,List.isEmpty_nil,ite_true,List.tail_cons,zeros_point]
  rfl

theorem raw_split (hn : n ≤ m+1) (hp : 0 < n) (h : ((oracle m).candidates G x).Nonempty) :
    let S := (oracle m).pick G x h
    let p := numbering S.1 S.2
    let A := G.inside S.1
    raw U ((point G x,maskOf D)::ps,acc) =
      ((point (Decomposition.quotient G p.left) (CostLP.restrict A x),maskOf (D ∩ A)) ::
      (point (Decomposition.quotient G p.right) (CostLP.restrict Aᶜ x),maskOf (D ∩ Aᶜ)) ::
      ps,acc) := by
  intro S p A
  have hs : (maskOf S.1).isEmpty = false := by
    cases he : maskOf S.1 with
    | nil => have := mask_length S.1; rw [he,List.length_nil] at this; omega
    | cons => rfl
  simp only [raw,List.isEmpty_cons,Bool.false_eq_true,ite_false,List.headD_cons,
    select_pick U G x hn h,show (maskOf ((oracle m).pick G x h).1).isEmpty = false from hs,
    List.tail_cons,descend,ite_true,edges_point,
    other_mask,mask_and]
  rw [child_left S.1 S.2,child_right S.1 S.2]

end ThinTrees.Runtime.TightSearch
