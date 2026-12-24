module

public import ThinTrees.ExecSchedule

@[expose] public section

/-! # Assemble the rational panel from the stored response blocks

The unlabelled block comes first. The other blocks stay in the supplied
edge order. Normalize all blocks by the same sum of traces. -/

namespace ThinTrees.Runtime.Series
open Turing.MultiTapeTM ComputableInPolyTime Refined Form Form.Taylor
open Deletion.Metric (Table table encTable)
open LeafLP (Order)

abbrev Family := List Table
abbrev encFamily := encList encTable
abbrev Past := List Family
abbrev encPast := encList encFamily
abbrev Settings := ℕ × ℕ × ℕ
abbrev encSettings := encProd encUnary (encProd encUnary encUnary)
abbrev Input := Settings × Past
abbrev encInput := encProd encSettings encPast

def shift (x : Input) (s : ℕ) : Table :=
  let n := x.1.1
  let t := x.1.2.1
  let N := ticks n t x.1.2.2
  let ρ := 1 / (inverseRate n t:ℚ)
  (List.range n).map fun i => (List.range n).map fun l =>
    -(ρ/4/boundQ n t) * (x.2.map fun q => Deletion.Metric.read (q.getD s []) i l).sum +
      (ρ/4*N) * (if i = l then 1 else 0)

def sums (x : Input) :=
  let n := x.1.1
  let t := x.1.2.1
  let N := ticks n t x.1.2.2
  (List.range (x.1.2.2+1)).map fun s =>
    sum (n,testBits (n+t),shift x s) (order n t N)

def trace (A : Table) := ((List.range A.length).map fun i => Deletion.Metric.read A i i).sum

def divide (r : ℚ) (A : Table) := A.map fun v => v.map fun q => q / r

def panels (x : Input) :=
  let l := sums x
  l.map (divide (l.map trace).sum)

variable {n m t j : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
    {P : Pool T} (L : Order P.Edge) {H : History P}

def labels := none :: L.elems.map some
def pack (A : Panel P) : Family := (labels L).map (fun e => table (A e))
def history (H : History P) (j : ℕ) := (List.range j).map fun k => pack L (H k).blocks
def input (H : History P) (j : ℕ) : Input :=
  ((n,t,Fintype.card P.Edge),history L H j)

theorem length : (labels L).length = Fintype.card P.Edge + 1 := by
  have h : L.elems.toFinset = Finset.univ := by ext; simp [L.all]
  rw [labels,List.length_cons,List.length_map,← List.toFinset_card_of_nodup L.nodup,
    h,Finset.card_univ]

theorem get (A : Panel P) (i : Fin (labels L).length) :
    (pack L A).getD i.val [] = table (A ((labels L).get i)) := by
  rw [pack,List.getD, List.getElem?_map,List.getElem?_eq_getElem i.isLt]
  rfl

theorem shift_eq (H : History P) (j : ℕ) (i : Fin (labels L).length) :
    shift (input L H j) i.val = table (block H j ((labels L).get i)) := by
  simp only [shift,input,history,tabulate_eq,List.map_ofFn,Function.comp_def,get,table,
    Deletion.Metric.read,lookup,List.ofFn_injective.eq_iff]
  funext u
  apply congrArg List.ofFn
  funext v
  simp only [block,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,one_div,
    Matrix.one_apply,Fin.ext_iff,List.sum_ofFn]
  rw [Fin.sum_univ_eq_sum_range (fun k => (H k).blocks ((labels L).get i) u v) j]

noncomputable section

def raw (H : History P) (j : ℕ) (e : Option P.Edge) :=
  series (block H j e) (firstOrder n t (rounds P))

theorem sums_eq (hj : j ≤ rounds P) (h : ValidHistory H j) :
    sums (input L H j) = pack L (raw H j) := by
  let f := fun i => sum (n,testBits (n+t),shift (input L H j) i)
    (order n t (ticks n t (Fintype.card P.Edge)))
  change (List.range (Fintype.card P.Edge+1)).map f = _
  rw [← length L,tabulate_eq,pack]
  conv => rhs; rw [← List.ofFn_get (labels L),List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  unfold f
  rw [shift_eq,order_eq,time_eq,sum_block hj h]
  rfl

theorem trace_eq (A : Matrix (Fin n) (Fin n) ℚ) : trace (table A) = A.trace := by
  simp only [trace,table,List.length_ofFn,tabulate_eq,Deletion.Metric.read,lookup,List.sum_ofFn]
  rfl

theorem trace_sum (A : Panel P) :
    ((pack L A).map trace).sum = ∑ e, (A e).trace := by
  classical
  have h : L.elems.toFinset = Finset.univ := by ext; simp [L.all]
  simp only [pack,labels,List.map_cons,List.sum_cons,List.map_map,Function.comp_def,trace_eq,
    ← List.sum_toFinset _ L.nodup,h,Fintype.sum_option]

theorem panels_eq (hj : j ≤ rounds P) (h : ValidHistory H j) :
    panels (input L H j) = pack L (panel P H j) := by
  simp only [panels,sums_eq L hj h,trace_sum]
  rw [pack,List.map_map,pack]
  apply List.map_congr_left
  intro e _
  simp only [Function.comp_def,divide,table,List.map_ofFn,List.ofFn_injective.eq_iff]
  funext i
  apply congrArg List.ofFn
  funext l
  simp only [panel,time_eq,Matrix.blockDiag_apply,reduced,Matrix.of_apply,
    blocks,series_block,Matrix.blockDiagonal_apply_eq,Matrix.trace_blockDiagonal,raw]

end
end ThinTrees.Runtime.Series
