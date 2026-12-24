module

public import ThinTrees.ExecSitesData

@[expose] public section

/-! # Forced-pair closure on an explicitly encoded quotient

Use the six arc groups of the integer network, retaining zero capacity
arcs. The two rate coefficients and the forcing penalty are in binary.
Quotient vertices have unary labels, even in disconnected instances. -/

namespace ThinTrees.Runtime.ExecSites.Dense
open Turing.MultiTapeTM ComputableInPolyTime
open CostLP.IntegerCut.EK CostLP.IntegerCut.EK.Binary
open Deletion.Orient (Quotient encQuotient)
open LeafLP (encPair)

abbrev Job := Quotient × Rate
abbrev encJob := encProd encQuotient encRate
abbrev Probe := Job × List Bool
abbrev encProbe := encProd encJob encBits
abbrev Pair := Probe × ℕ × ℕ
abbrev encPairJob := encProd encProbe encPair

def force (x : Job) := Site.DenseSearch.penalty x.1.1 x.1.2.length x.2.1 x.2.2

def build (y : Pair) : Instance :=
  let n := y.1.1.1.1
  let g := y.1.1.1.2
  let m := g.length
  let a := y.1.1.2.1
  let b := y.1.1.2.2
  let u := force y.1.1
  let sn := n+m+1
  let tn := n+m
  (n,m,
    (((List.range m).map fun e => (sn,n+e,b)) ++
     ((List.range n).map fun v => (v,tn,a))) ++
    ((((List.range m).map fun e => (n+e,(g.getD e (0,0)).1,u)) ++
      ((List.range m).map fun e => (n+e,(g.getD e (0,0)).2,u))) ++
     (((List.range n).map fun v =>
       (sn,v,if v = y.2.1 then u else if v = y.2.2 then u else 0)) ++
      ((List.range n).map fun v => (v,tn,if y.1.2.getD v false then 0 else u)))))

theorem force_time : ComputableInPolyTime force encJob encNat := by
  have g := fst encQuotient encRate
  have r := snd encQuotient encRate
  exact binary_add' (binary_add' (binary_mul' r.snd' (unary_to_binary.comp g.snd'.length_list'))
    (binary_mul' r.fst' (unary_to_binary.comp g.fst'))) r.snd'

theorem build_time : ComputableInPolyTime build encPairJob encInstance := by
  have x := fst encProbe encPair
  have n := x.fst'.fst'.fst'
  have g := x.fst'.fst'.snd'
  have m := g.length_list'
  have t := snd encProbe encPair
  have y := fst encPairJob encUnary
  have j := snd encPairJob encUnary
  have v := unary_to_binary.comp j
  have e := unary_to_binary.comp (unary_add' (n.comp y) j)
  have w := listGetDWithInput (g.comp y) j (0,0)
  have u := force_time.comp (x.fst'.comp y)
  have tn := unary_to_binary.comp ((unary_add' n m).comp y)
  have sn := unary_to_binary.comp ((unary_succ.comp (unary_add' n m)).comp y)
  have h₁ := ite_decide (j.decide_eq' (t.fst'.comp y)) u
    (ite_decide (j.decide_eq' (t.snd'.comp y)) u (const 0))
  have h₂ := (bitsGetDWithInput (x.snd'.comp y) j false).ite (const 0) u
  unfold build
  dsimp only
  refine n.prod (m.prod (listAppend' (listAppend' ?_ ?_)
    (listAppend' (listAppend' ?_ ?_) (listAppend' ?_ ?_))))
  · apply listTabulate m
    exact sn.prod (e.prod (x.fst'.snd'.snd'.comp y))
  · apply listTabulate n
    exact v.prod (tn.prod (x.fst'.snd'.fst'.comp y))
  · apply listTabulate m
    exact e.prod ((unary_to_binary.comp w.fst').prod u)
  · apply listTabulate m
    exact e.prod ((unary_to_binary.comp w.snd').prod u)
  · apply listTabulate n
    exact sn.prod (v.prod h₁)
  · apply listTabulate n
    exact v.prod (tn.prod h₂)

variable {n m : ℕ}

private lemma split {α : Type} (f : Fin (n+m) → α) :
    List.ofFn f = (List.ofFn fun i => f (Fin.castAdd m i)) ++
      List.ofFn (fun i => f (Fin.natAdd n i)) := List.ofFn_add

theorem build_eq (G : Graph n m) (a b : ℕ) (S : Finset (Fin n)) (u v : Fin n) :
    build (((graph G,a,b),maskOf S),u.val,v.val) =
      request (Site.DenseSearch.network G a b S u v) := by
  simp only [build,force,graph,List.length_ofFn,request,tabulate_eq,
    arcNumber,split,Equiv.symm_trans_apply,finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd,Equiv.sumCongr_symm,Equiv.sumCongr_apply,Sum.map_inl,
    Sum.map_inr,lookup,mask_lookup,decide_eq_true_eq,Fin.val_inj]
  simp only [entry,Site.DenseSearch.network,number,Closure.source,Closure.sink,Closure.edge,Closure.vertex,
    Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,Sum.map_inr,finSumFinEquiv_apply_left,
    finSumFinEquiv_apply_right,Fin.val_natAdd,Fin.val_castAdd,Finset.mem_insert,
    Finset.mem_singleton,Finset.mem_compl,ite_or,ite_not]
  rfl

end ThinTrees.Runtime.ExecSites.Dense
