module

public import ThinTrees.ExecSitesData
public import ThinTrees.RuntimeDet
public import ThinTrees.RuntimeDeletionMetricTime
public import ThinTrees.ExecTerminalOrder

@[expose] public section

/-! # Binary grounded incidence and the two signing Laplacians

The first matrix uses the original packing before pruning, since its
edge multiplicities need not be recoverable from the surviving quotients.
The second matrix uses the rescaled weights in each quotient. -/

namespace ThinTrees.ExecSigning
open ThinTrees.Runtime RuntimeDet DenseLP.Binary Matrix
open Turing.MultiTapeTM ComputableInPolyTime Marginal
open Runtime.Deletion.Metric (read read_time)

def dim (g : GraphData) := min g.2.length (g.1-1)

def delta (u i : ℕ) := if u = i+1 then (1:ℚ) else 0

def edge (g : GraphData) (e i : ℕ) :=
  let p := g.2.getD e (0,0)
  delta p.1 i - delta p.2 i

def lap (n : ℕ) (g : GraphData) (q : List ℚ) : Mat :=
  (List.range n).map fun i => (List.range n).map fun j =>
    ((List.range q.length).map fun e =>
      q.getD e 0 * (edge g e i * edge g e j)).sum

def usage (g : GraphData) (s : Face.Trees) : List ℚ :=
  (List.range g.2.length).map fun e =>
    (s.map fun w => if w.getD e false then (1:ℚ) else 0).sum

def augment (g : GraphData) (s : Face.Trees) (L : Mat) : Mat :=
  let a := lap L.length g (usage g s)
  (List.range L.length).map fun i => (List.range L.length).map fun j =>
    read a i j + read L i j

section Time
variable {X : Type} {enc : X ↪ List Bool} {g : X → GraphData} {n e i : X → ℕ}
  {q : X → List ℚ} {s : X → Face.Trees} {L : X → Mat}

theorem dim_time : ComputableInPolyTime dim encGraphData encUnary :=
  binary_min_unary' (snd encNat (encList (encProd encNat encNat))).length_list'
    (binary_sub' (fst _ _) (const 1))

theorem delta_time (he : ComputableInPolyTime e enc encNat)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => delta (e x) (i x)) enc encRat :=
  ite_decide (he.decide_eq' (unary_to_binary.comp (unary_succ.comp hi))) (const 1) (const 0)

theorem edge_time (hg : ComputableInPolyTime g enc encGraphData)
    (he : ComputableInPolyTime e enc encUnary) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => edge (g x) (e x) (i x)) enc encRat := by
  have h := listGetDWithInput hg.snd' he (0,0)
  exact rat_sub' (delta_time h.fst' hi) (delta_time h.snd' hi)

theorem lap_time (hn : ComputableInPolyTime n enc encUnary)
    (hg : ComputableInPolyTime g enc encGraphData) (hq : ComputableInPolyTime q enc encVec) :
    ComputableInPolyTime (fun x => lap (n x) (g x) (q x)) enc encMat := by
  have hx := fst enc encUnary
  have hy := fst (encProd enc encUnary) encUnary
  have hz := fst (encProd (encProd enc encUnary) encUnary) encUnary
  have he := snd (encProd (encProd enc encUnary) encUnary) encUnary
  have hr := hg.comp hz.fst'.fst'
  unfold lap
  apply listTabulate hn
  apply listTabulate (hn.comp hx)
  apply rat_sum.comp
  apply listTabulate ((hq.comp hy.fst').length_list')
  exact rat_mul' (listGetDWithInput (hq.comp hz.fst'.fst') he 0)
    (rat_mul' (edge_time hr he hz.fst'.snd') (edge_time hr he hz.snd'))

theorem usage_time (hg : ComputableInPolyTime g enc encGraphData)
    (hs : ComputableInPolyTime s enc Face.encTrees) :
    ComputableInPolyTime (fun x => usage (g x) (s x)) enc encVec := by
  have hx := fst enc encUnary
  have hv := fst (encProd enc encUnary) encBits
  unfold usage
  apply listTabulate hg.snd'.length_list'
  apply rat_sum.comp
  apply mapWithInput (hs.comp hx)
  exact (bitsGetDWithInput (snd _ _) hv.snd' false).ite (const 1) (const 0)

theorem augment_time (hg : ComputableInPolyTime g enc encGraphData)
    (hs : ComputableInPolyTime s enc Face.encTrees) (hl : ComputableInPolyTime L enc encMat) :
    ComputableInPolyTime (fun x => augment (g x) (s x) (L x)) enc encMat := by
  have hn := hl.length_list'
  have ha := lap_time hn hg (usage_time hg hs)
  have hx := fst enc encUnary
  have hy := fst (encProd enc encUnary) encUnary
  unfold augment
  apply listTabulate hn
  apply listTabulate (hn.comp hx)
  exact rat_add' (read_time (ha.comp hy.fst') hy.snd' (snd _ _))
    (read_time (hl.comp hy.fst') hy.snd' (snd _ _))

end Time

variable {n m t : ℕ} {G : Graph (n+1) m} {z : QVector m} (T : Pack G (real z) t)

lemma dim_eq (h : n ≤ m) : dim (graph G) = n := by simp [dim,graph,h]

lemma delta_eq (u : Fin (n+1)) (i : Fin n) :
    delta u.val i.val = Frame.unitAt ℚ u i := by
  cases u using Fin.cases <;> simp [Frame.unitAt,delta,Pi.single_apply,Fin.ext_iff,eq_comm]

lemma edge_eq (e : Fin m) (i : Fin n) : edge (graph G) e.val i.val = Frame.edge G ℚ e i := by
  simp only [edge,graph,lookup,delta_eq,Frame.edge,Pi.sub_apply]

theorem lap_eq (q : Frame.Weights m) :
    lap n (graph G) (List.ofFn q) = pack (Frame.rationalS G q) := by
  simp only [lap,tabulate_eq,List.length_ofFn,List.sum_ofFn,lookup,edge_eq,
    pack,Frame.rationalS,List.ofFn_injective.eq_iff,funext_iff,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply]
  simp

theorem usage_eq : usage (graph G) (Face.trees T) = List.ofFn (fun e => (T.usage e:ℚ)) := by
  simp only [usage,graph,List.length_ofFn,tabulate_eq,Face.trees,List.map_ofFn,List.sum_ofFn,
    Function.comp_def,mask_lookup,decide_eq_true_eq,Pack.usage,mark,Nat.cast_sum,Nat.cast_ite,
    Nat.cast_one,Nat.cast_zero]

theorem augment_eq (L : Square n) :
    augment (graph G) (Face.trees T) (pack L) = pack (Bundle.augmented T L) := by
  simp only [augment,usage_eq,show (pack L).length = n from List.length_ofFn,lap_eq,tabulate_eq]
  simp only [Deletion.Metric.read,pack,lookup,Bundle.augmented,List.ofFn_injective.eq_iff,funext_iff,Matrix.add_apply]
  simp

end ThinTrees.ExecSigning
