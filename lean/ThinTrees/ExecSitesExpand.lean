module

public import ThinTrees.ExecSitesBranch
public import ThinTrees.ExecSitesDense

@[expose] public section

/-! # A restart replaces one quotient by its two children

All unaffected indices remain in order. The new ordering is the prefix
sum enumeration of one- and two-element blocks used by indexedExpand. -/

namespace ThinTrees.Runtime.ExecSites
open Turing.MultiTapeTM ComputableInPolyTime
open Marginal Refined CostLP.IntegerCut CostLP.IntegerCut.EK
open Site.DenseSearch (Fork)
open Deletion.Round (ids)

def replace (l : List Cell) (i : ℕ) (d : List Cell) :=
  (List.range l.length).flatMap fun j => if i = j then d else [l.getD j default]

variable (U : UniformProgram)

def changeAt (x : Trial) (i : ℕ) (u w : List ℕ) :=
  let z := choice U x i u w
  let l := x.2.2.1
  let c := l.getD i default
  replace l i (fork (vertices x.1) x.2.1 c z.1 z.2)

theorem replace_time {X : Type} {enc : X ↪ List Bool}
    {l d : X → List Cell} {i : X → ℕ}
    (hl : ComputableInPolyTime l enc encFamily) (hi : ComputableInPolyTime i enc encUnary)
    (hd : ComputableInPolyTime d enc encFamily) :
    ComputableInPolyTime (fun x => replace (l x) (i x) (d x)) enc encFamily := by
  have h := fst enc encUnary
  have hj := snd enc encUnary
  unfold replace
  apply flatMapWithInput (range.comp hl.length_list')
  exact ite_decide ((hi.comp h).decide_eq' hj) (hd.comp h)
    (cons' (listGetDWithInput (hl.comp h) hj default) (const []))

theorem changeAt_time :
    ComputableInPolyTime (fun p => changeAt U p.1 p.2.1 p.2.2.1 p.2.2.2)
      encChoice encFamily := by
  have h := id' (encIn := encChoice)
  have x := h.fst'
  have l := x.snd'.snd'.fst'
  have i := h.snd'.fst'
  have z := choice_time U
  have c := listGetDWithInput l i default
  have f := fork_time (vertices_time.comp x.fst') x.snd'.fst' c z.fst' z.snd'
  exact replace_time l i f

variable {n m t K : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  (A : Refined T) (v : Prices A) (i : Fin A.q)

def contents {P : Site n m} (B : Block G t P) :=
  List.ofFn fun j => cell (B.family.site (B.index j)) (B.price (B.index j))

theorem flatten_eq (L : ∀ i, Block G t (A.site i)) :
    (List.ofFn fun j => contents (L j)).flatten =
      family (A.indexedExpand L) (A.indexedPrices L) :=
  ofFn_sigma (fun i => (L i).count) fun e =>
    cell ((L e.1).family.site ((L e.1).index e.2)) ((L e.1).price ((L e.1).index e.2))

theorem children_eq {P : Site n m} (B : Fork G P t K) :
    contents (children B) = [cell B.left B.inner,cell B.right B.outer] := by
  simp only [contents,children,List.ofFn_succ,List.ofFn_zero]
  rfl

theorem unchanged_eq (j : Fin A.q) :
    contents (unchanged v j) = [cell (A.site j) (v.atSite j)] := by
  simp only [contents,unchanged,List.ofFn_succ,List.ofFn_zero]
  rfl

theorem replace_eq (B : Fork G (A.site i) t K) :
    replace (family A v) i.val [cell B.left B.inner,cell B.right B.outer] =
      family (A.indexedExpand (amendOne v i B)) (A.indexedPrices (amendOne v i B)) := by
  rw [← flatten_eq]
  simp only [replace,List.flatMap_def,family,List.length_ofFn,tabulate_eq,lookup,Fin.val_inj]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext j
  by_cases h : i = j
  · subst j
    simp only [amendOne,dite_true,ite_true,children_eq]
  simp only [amendOne,dite_eq_right h,ite_eq_right h,unchanged_eq]

theorem changeAt_general (p : Point) (l : Face.Trees) (hp : vertices p = n+1)
    (o : PackingAlgorithm.Optimizer (A.site i).ne t 1 K) (ho : o.partition = none)
    {u w : Finset (Fin ((A.site i).rank+1))}
    (ht : (A.site i).Test t (tau t) u w) (h : Gate t) :
    let B := v.split edmondsKarp i o ht h.pos h.large
    changeAt U (p,t,family A v,l) i.val (ids u) (ids w) =
      family B.state B.prices := by
  intro B
  have hi : (family A v).getD i.val default = cell (A.site i) (v.atSite i) := lookup _ _ _
  simp only [changeAt,choice_eq,hp,hi]
  rw [fork_eq edmondsKarp o ho (A.ready i).compat (v.sound i) ht h.pos h.large,replace_eq]
  rfl

theorem changeAt_eq {z : QVector m} {T : Pack G (real z) t}
    (A : Refined T) (v : Prices A) (i : Fin A.q) (hz : real z ∈ G.poly)
    (o : PackingAlgorithm.Optimizer (A.site i).ne t 1 K) (ho : o.partition = none)
    {u w : Finset (Fin ((A.site i).rank+1))}
    (ht : (A.site i).Test t (tau t) u w) (h : Gate t) :
    let B := v.split edmondsKarp i o ht h.pos h.large
    changeAt U (point G z,t,family A v,Face.trees T) i.val (ids u) (ids w) =
      family B.state B.prices :=
  changeAt_general U A v i (point G z) (Face.trees T) (vertices_point G z (order_bound hz))
    o ho ht h

end ThinTrees.Runtime.ExecSites
