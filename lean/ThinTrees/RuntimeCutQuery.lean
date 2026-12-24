module

public import ThinTrees.RuntimeCut
public import ThinTrees.RuntimeGraph
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary

@[expose] public section

/-! # Integer closure queries from rational graphs

The scale is a product of binary denominators. Each point coordinate
contributes a single arc with its scaled capacity. The two forcing arcs
at each vertex retain their labels even when their capacity is zero.
-/

namespace ThinTrees.CostLP.IntegerCut.EK.Binary
open ThinTrees.Runtime Marginal
open Turing.MultiTapeTM ComputableInPolyTime

abbrev Query := Point × Entry
abbrev encQuery := encProd encPoint encEntry

def denominator (v : List ℚ) := (v.map Rat.den).prod

def weights (v : List ℚ) :=
  v.map fun q => denominator v / q.den * q.num.natAbs

def large (z : Point) :=
  (weights z.2).sum + denominator z.2 * vertices z + denominator z.2

def build (y : Query) : Instance :=
  let n := vertices y.1
  let x := y.1.2
  let m := x.length
  let t := y.2
  let u := large y.1
  let g := y.1.1.2
  let w := weights x
  let sn := n + m + 1
  let tn := n + m
  (n,m,
    (((List.range m).map fun e => (sn, n + e, w.getD e 0)) ++
     ((List.range n).map fun v => (v, tn, denominator x))) ++
    ((((List.range m).map fun e => (n+e, (g.getD e (0,0)).1, u)) ++
      ((List.range m).map fun e => (n+e, (g.getD e (0,0)).2, u))) ++
     (((List.range n).map fun v =>
       (sn, v, if v = t.1 then u else if v = t.2.1 then u else 0)) ++
      ((List.range n).map fun v => (v, tn, if v = t.2.2 then u else 0)))))

theorem denominator_time : ComputableInPolyTime denominator (encList encRat) encNat :=
  binary_prod.comp (ComputableInPolyTime.map rat_den)

theorem weights_time : ComputableInPolyTime weights (encList encRat) (encList encNat) := by
  have hv := fst (encList encRat) encRat
  have hq := snd (encList encRat) encRat
  unfold weights
  exact mapWithInput id'
    (binary_mul' (binary_div' (denominator_time.comp hv) (rat_den.comp hq))
      (intBin_natAbs.comp (rat_num.comp hq)))

theorem large_time : ComputableInPolyTime large encPoint encNat := by
  have hx := snd encGraphData (encList encRat)
  have hd := denominator_time.comp hx
  exact binary_add' (binary_add' (binary_sum.comp (weights_time.comp hx))
    (binary_mul' hd (unary_to_binary.comp vertices_time))) hd

theorem build_time : ComputableInPolyTime build encQuery encInstance := by
  have hz := fst encPoint encEntry
  have hn := vertices_time.comp hz
  have hm := length_list' hz.snd'
  have ht := snd encPoint encEntry
  have hy := fst encQuery encUnary
  have hj := snd encQuery encUnary
  have hv := unary_to_binary.comp hj
  have he := unary_to_binary.comp (unary_add' (hn.comp hy) hj)
  have hg := listGetDWithInput (hz.fst'.snd'.comp hy) hj (0,0)
  have hw := listGetDWithInput ((weights_time.comp hz.snd').comp hy) hj 0
  have hu := (large_time.comp hz).comp hy
  have hd := (denominator_time.comp hz.snd').comp hy
  have htn := unary_to_binary.comp ((unary_add' hn hm).comp hy)
  have hsn := unary_to_binary.comp ((unary_succ.comp (unary_add' hn hm)).comp hy)
  have h₁ := ite_decide (hv.decide_eq' (ht.fst'.comp hy)) hu
    (ite_decide (hv.decide_eq' (ht.snd'.fst'.comp hy)) hu (const 0))
  have h₂ := ite_decide (hv.decide_eq' (ht.snd'.snd'.comp hy)) hu (const 0)
  unfold build
  dsimp only
  refine hn.prod (hm.prod (listAppend' (listAppend' ?_ ?_)
    (listAppend' (listAppend' ?_ ?_) (listAppend' ?_ ?_))))
  · apply listTabulate hm
    exact hsn.prod (he.prod hw)
  · apply listTabulate hn
    exact hv.prod (htn.prod hd)
  · apply listTabulate hm
    exact he.prod (hg.fst'.prod hu)
  · apply listTabulate hm
    exact he.prod (hg.snd'.prod hu)
  · apply listTabulate hn
    exact hsn.prod (hv.prod h₁)
  · apply listTabulate hn
    exact hv.prod (htn.prod h₂)

variable {n m : ℕ}

def triple (t : Closure.Triple n) : Entry := (t.1.val,t.2.1.val,t.2.2.val)

lemma denominator_eq (x : QVector m) : denominator (List.ofFn x) = scale x := by
  simp only [denominator,List.map_ofFn,List.prod_ofFn,Function.comp_def,scale]

lemma weights_eq (x : QVector m) : weights (List.ofFn x) = List.ofFn (scaled x) := by
  simp only [weights,denominator_eq,List.map_ofFn,Function.comp_def]
  rfl

lemma large_eq (G : Graph n m) (x : QVector m) (hn : n ≤ m+1) :
    large (point G x) = penalty n x := by
  rw [large,vertices_point G x hn]
  simp only [point,weights_eq,List.sum_ofFn,denominator_eq,penalty]

private lemma ofFn_split {α : Type} (f : Fin (n+m) → α) :
    List.ofFn f = (List.ofFn fun i => f (Fin.castAdd m i)) ++
      List.ofFn (fun i => f (Fin.natAdd n i)) := List.ofFn_add

theorem build_request (G : Graph n m) (x : QVector m) (t : Closure.Triple n) (hn : n ≤ m+1) :
    build (point G x,triple t) = request (data G x t) := by
  simp only [build,vertices_point G x hn,large_eq G x hn]
  simp only [point,graph,List.length_ofFn,weights_eq,denominator_eq,request,tabulate_eq,
    arcNumber,ofFn_split,Equiv.symm_trans_apply,finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd,Equiv.sumCongr_symm,Equiv.sumCongr_apply,Sum.map_inl,
    Sum.map_inr,lookup,triple,Fin.val_inj]
  simp only [entry,data,number,Closure.source,Closure.sink,Closure.edge,Closure.vertex,
    Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,Sum.map_inr,finSumFinEquiv_apply_left,
    finSumFinEquiv_apply_right,Fin.val_natAdd,Fin.val_castAdd,Finset.mem_insert,
    Finset.mem_singleton,ite_or]
  rfl

variable (U : UniformProgram)
def cut (y : Query) := solve U (build y)

theorem cut_time : ComputableInPolyTime (cut U) encQuery encAnswer :=
  (solve_time U).comp build_time

theorem cut_eq (G : Graph n m) (x : QVector m) (t : Closure.Triple n) (hn : n ≤ m+1) :
    cut U (point G x,triple t) = answer ((routine edmondsKarp m).solve G x t) := by
  rw [cut,build_request G x t hn,solve_request]
  rfl

end ThinTrees.CostLP.IntegerCut.EK.Binary
