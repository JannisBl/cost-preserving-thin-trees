module

public import ThinTrees.ExecSitesRecords

@[expose] public section

/-! # Tight-set decomposition carrying the original vertex bags

The stack contains both quotient points and their current bags. Each
split uses the minimum-cut routine from the face decomposition. Record
expansion runs only after the traversal, once per terminal point. -/

namespace ThinTrees.Runtime.ExecSites
open Turing.MultiTapeTM ComputableInPolyTime
open Marginal CostLP.IntegerCut.EK Finset
open TightSearch (select select_time child child_time)
open Deletion.Visit (encBags)

abbrev Stack := List Pending × List Pending
abbrev encStack := encProd (encList encPending) (encList encPending)

def beginAt (p : Point) : Stack :=
  ([(p,(List.range (vertices p)).map fun i => [i])],[])

def descend (N : ℕ) (p : Pending) (s : List Bool) (b : Bool) : Pending :=
  (child b p.1 s,merge b N p.2 s)

variable (U : UniformProgram)

def raw (N : ℕ) (q : Stack) : Stack :=
  if q.1.isEmpty then q else
  let p := q.1.headD default
  let s := select U p.1
  if s.isEmpty then
    (q.1.tail,q.2 ++ [p])
  else
    (descend N p s true :: descend N p s false :: q.1.tail,q.2)

def step (r : ℕ × ℕ) (q : Stack) : Stack :=
  let z := raw U r.1 q
  if (encStack z).length ≤ (encStack q).length + r.2 then z else q

theorem begin_time : ComputableInPolyTime beginAt encPoint encStack := by
  have h := mapWith (cons' (snd encPoint encUnary) (const [])) id' (range.comp vertices_time)
  exact (cons' (id'.prod h) (const [])).prod (const [])

theorem descend_time {X : Type} {enc : X ↪ List Bool} {N : X → ℕ} {p : X → Pending}
    {s : X → List Bool} (hn : ComputableInPolyTime N enc encUnary)
    (hp : ComputableInPolyTime p enc encPending) (hs : ComputableInPolyTime s enc encBits)
    (b : Bool) :
    ComputableInPolyTime (fun x => descend (N x) (p x) (s x) b) enc encPending :=
  ((child_time b).comp (hp.fst'.prod hs)).prod (merge_time b hn hp.snd' hs)

theorem raw_time : ComputableInPolyTime (fun p => raw U p.1 p.2)
    (encProd encUnary encStack) encStack := by
  have hn := fst encUnary encStack
  have hq := snd encUnary encStack
  have hl := hq.fst'
  have hr := hq.snd'
  have hp := (headD default (encA := encPending)).comp hl
  have hs := (select_time U).comp hp.fst'
  have ht := (tail (encA := encPending)).comp hl
  have hdone := ht.prod (listAppend' hr (cons' hp (const [])))
  have hsplit := (cons' (descend_time hn hp hs true) (cons' (descend_time hn hp hs false) ht)).prod hr
  exact ((listIsEmpty (encA := encPending)).comp hl).ite hq
    (((listIsEmpty (encA := encBool)).comp hs).ite hdone hsplit)

theorem step_time : ComputableInPolyTime (fun p => step U p.1 p.2)
    (encProd LeafLP.encPair encStack) encStack := by
  have ha := fst LeafLP.encPair encStack
  have hq := snd LeafLP.encPair encStack
  have hr := (raw_time U).comp (ha.fst'.prod hq)
  have len := encoding_length encStack
  exact ite_decide (unary_le' (len.comp hr)
    (unary_add' (len.comp hq) ha.snd')) hr hq

theorem step_nil (r : ℕ × ℕ) (acc : List Pending) : step U r ([],acc) = ([],acc) := by
  simp [step,raw]

theorem step_of_size {s z : Stack} {r : ℕ × ℕ} (he : raw U r.1 s = z)
    (hs : (encStack z).length ≤ (encStack s).length + r.2) : step U r s = z := by
  simp only [step,he,ite_eq_left hs]

def bagBound (k : ℕ) := k*(2*(k*(2*k+1))+1)
def pendingBound (k : ℕ) := 2*TightSearch.budget k+1+bagBound k
def growth (k : ℕ) := 8*pendingBound k+4

theorem growth_poly : Time.Poly growth := by
  unfold growth pendingBound bagBound
  repeat' first | exact TightSearch.budget_poly | exact Time.Poly.id | exact Time.Poly.const _ |
    apply Time.Poly.mul | apply Time.Poly.add

def traverse (p : Point) :=
  ((step U (vertices p,growth ((encPoint p).length+1)))^[TightSearch.ticks p] (beginAt p)).2

theorem traverse_time : ComputableInPolyTime (traverse U) encPoint (encList encPending) := by
  have hg := growth_poly.unary.comp (unary_succ.comp (encoding_length encPoint))
  have ht := unary_mul' (const 2) (unary_succ.comp vertices_time)
  refine (iterateWith_of_bounded_growth (step := step U) (vertices_time.prod hg) ht begin_time
    (step_time U) hg.polyBounded ?_).snd'
  intro x q
  unfold step
  dsimp only
  split
  · assumption
  · exact Nat.le_add_right _ _

variable {n m d k : ℕ} {H : Graph d m} {z : QVector m}

lemma bags_le (B : Site.Bags n d) (hn : n+1 ≤ k) (hd : d ≤ k) :
    (encBags (bags B)).length ≤ bagBound k := by
  refine length_encList_le_mul _ (List.length_ofFn.le.trans hd) ?_
  intro p hp
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
  refine length_encList_le_mul _ (by
    rw [Deletion.Round.ids_length]
    exact (card_le_univ _).trans (by simpa using hn)) ?_
  intro a ha
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha
  simpa using v.isLt.le.trans hn

lemma pending_le (B : Site.Bags n d) (hn : n+1 ≤ k) (hd : d ≤ k) (hm : m ≤ k)
    (hb : Marginal.bits z ≤ k) :
    (encPending (point H z,bags B)).length ≤ pendingBound k := by
  rw [encPending,length_encProd]
  exact Nat.add_le_add (Nat.add_le_add_right
    (Nat.mul_le_mul_left 2 (TightSearch.point_le hd hm hb)) _) (bags_le B hn hd)

lemma push_size (p q r : Pending) (ps acc : List Pending)
    (hq : (encPending q).length ≤ pendingBound k) (hr : (encPending r).length ≤ pendingBound k) :
    (encStack (q::r::ps,acc)).length ≤ (encStack (p::ps,acc)).length + growth k := by
  simp only [encStack,length_encProd (encList encPending) (encList encPending),encList_cons,
    List.length_append,length_delimit,growth]
  omega

lemma append_size (p : Pending) (ps acc : List Pending) :
    (encStack (ps,acc ++ [p])).length ≤ (encStack (p::ps,acc)).length := by
  simp only [encStack,length_encProd (encList encPending) (encList encPending),encList_append,
    encList_cons,encList_nil,List.length_nil,List.length_append,length_delimit]
  omega

end ThinTrees.Runtime.ExecSites
