module

public import ThinTrees.ExecAttemptRows
public import ThinTrees.ExecAttemptData

@[expose] public section

/-! # Read out the averaged form and the edge penalties

The form is the unlabelled block of each row. Average its entries and
the penalties in the same row order, using the actual number of rows as
the denominator. The machine is total even on an empty list.
-/

namespace ThinTrees.Runtime.Attempt
open Turing.MultiTapeTM ComputableInPolyTime Marginal Refined
open Deletion.Metric (Table encTable table read_time)
open DenseLP.Binary (encVec)
open ExecSites (Trial encTrial Mean)

def meanMatrix (n : ℕ) (r : Rows) :=
  (List.range n).map fun i => (List.range n).map fun j =>
    (r.length:ℚ)⁻¹ * (r.map fun u => Deletion.Metric.read (u.1.headD []) i j).sum

def meanCosts (q : ℕ) (r : Rows) :=
  (List.range q).map fun i => (r.length:ℚ)⁻¹ * (r.map fun u => u.2.getD i 0).sum

def finish (x : Trial) (r : Rows) : Mean × List ℚ :=
  (meanMatrix (dim x) r,meanCosts (count x) r)

theorem reciprocal_time : ComputableInPolyTime (fun r => (r.length:ℚ)⁻¹)
    encRows encRat :=
  rat_inv' (rat_natCast.comp (unary_to_binary.comp (id' (encIn := encRows)).length_list'))

theorem meanMatrix_time : ComputableInPolyTime (fun p => meanMatrix p.1 p.2)
    (encProd encUnary encRows) encTable := by
  have hn := fst encUnary encRows
  have h := fst (encProd encUnary encRows) encUnary
  have k := fst (encProd (encProd encUnary encRows) encUnary) encUnary
  have j := snd (encProd (encProd encUnary encRows) encUnary) encUnary
  have p := fst LeafLP.encPair encEntry
  have v := (headD [] (encA := encTable)).comp (snd LeafLP.encPair encEntry).fst'
  have r := k.fst'.snd'
  have y := mapWith (read_time v p.fst' p.snd') (k.snd'.prod j) r
  have z := rat_mul' (reciprocal_time.comp r) (rat_sum.comp y)
  unfold meanMatrix
  apply listTabulate hn
  apply listTabulate (hn.comp h)
  exact z

theorem meanCosts_time : ComputableInPolyTime (fun p => meanCosts p.1 p.2)
    (encProd encUnary encRows) encVec := by
  have h := fst (encProd encUnary encRows) encUnary
  have i := snd (encProd encUnary encRows) encUnary
  have v := listGetDWithInput (snd encUnary encEntry).snd' (fst encUnary encEntry) 0
  have y := mapWith v i h.snd'
  unfold meanCosts
  apply listTabulate (fst encUnary encRows)
  exact rat_mul' (reciprocal_time.comp h.snd') (rat_sum.comp y)

theorem finish_time : ComputableInPolyTime (fun p => finish p.1 p.2)
    (encProd encTrial encRows) (encProd encTable encVec) := by
  have x := fst encTrial encRows
  have r := snd encTrial encRows
  exact (meanMatrix_time.comp ((dim_time.comp x).prod r)).prod
    (meanCosts_time.comp ((count_time.comp x).prod r))

section Spec
variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
    {P : Pool T} (L : LeafLP.Order P.Edge) (H : History P)

theorem meanMatrix_eq :
    meanMatrix n (rows L H (Refined.rounds P)) = table (exactMean H) := by
  rw [← time_eq]
  simp only [meanMatrix,rows,tabulate_eq,List.map_ofFn,List.length_ofFn,
    Function.comp_def,entry_form,Deletion.Metric.read,table,lookup,List.sum_ofFn]
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  simp only [exactMean,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply]
  rw [Fin.sum_univ_eq_sum_range (fun k => (H k).form i j)]

theorem meanCosts_eq :
    meanCosts (Fintype.card P.Edge) (rows L H (Refined.rounds P)) =
      L.elems.map (ExecSites.penalty H) := by
  classical
  have hl : L.elems.length = Fintype.card P.Edge := by
    have h : L.elems.toFinset = Finset.univ := by ext; simp [L.all]
    rw [← List.toFinset_card_of_nodup L.nodup,h,Finset.card_univ]
  rw [← time_eq,meanCosts]
  conv_lhs => arg 2; rw [← hl]
  rw [tabulate_eq]
  apply List.ext_getElem (by simp)
  intro i hi hi'
  have h : i < L.elems.length := by simpa using hi'
  have he (k : ℕ) : (entry L (H k)).2.getD i 0 = (H k).penalty L.elems[i] := by
    rw [entry,List.getD_eq_getElem _ _ (by simp [h]),List.getElem_map]
  simp only [List.getElem_ofFn,List.getElem_map,rows,tabulate_eq,List.map_ofFn,
    List.length_ofFn,Function.comp_def,he,List.sum_ofFn,ExecSites.penalty]
  rw [Fin.sum_univ_eq_sum_range (fun k => (H k).penalty L.elems[i])]

end Spec

theorem finish_eq {n m t : ℕ} {G : Graph (n+1) m} {z : QVector m} {T : Pack G (real z) t}
    (A : Refined T) (v : Refined.Prices A) (hz : real z ∈ G.poly) (H : History A.pool) :
    finish (input A v) (rows (ExecSites.order A.pool) H (Refined.rounds A.pool)) =
      (table (exactMean H),(ExecSites.order A.pool).elems.map (ExecSites.penalty H)) := by
  rw [finish,dim_eq A v hz,count_eq,meanMatrix_eq,meanCosts_eq]

end ThinTrees.Runtime.Attempt
