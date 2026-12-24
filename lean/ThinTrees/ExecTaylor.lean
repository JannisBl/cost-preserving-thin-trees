module

public import ThinTrees.RuntimeDeletionMetricTime
public import ThinTrees.RuntimeEntropyBisect

@[expose] public section

/-! # Taylor terms on one rational block

The guard bounds the encoded size of each intermediate matrix on
arbitrary inputs. The valid-history argument proves that it never
changes a term used by the algorithm. -/

namespace ThinTrees.Runtime.Series
open Turing.MultiTapeTM ComputableInPolyTime Form.Taylor
open Optimization (Bits)
open Deletion.Metric (table Table encTable read read_time)
open DenseLP.Binary (encVec)

abbrev Request := ℕ × ℕ × Table
abbrev encRequest := encProd encUnary (encProd encUnary encTable)
abbrev State := ℕ × Table
abbrev encState := encProd encUnary encTable

def identity (n : ℕ) : Table :=
  (List.range n).map fun i => (List.range n).map fun j => if i = j then 1 else 0

def next (n : ℕ) (w : Table) (s : State) : Table :=
  (List.range n).map fun i => (List.range n).map fun j =>
    ((List.range n).map fun k => read s.2 i k * read w k j).sum / (s.1+1:ℕ)

def capacity (n b : ℕ) := n * (2 * (n * (2 * (3*b + 6) + 1)) + 1)

def step (x : Request) (s : State) : State :=
  let a := next x.1 x.2.2 s
  (s.1+1,if (encTable a).length ≤ capacity x.1 x.2.1 then a else [])

def evaluate (x : Request) (k : ℕ) :=
  ((step x)^[k] (0,identity x.1)).2

def sum (x : Request) (a : ℕ) : Table :=
  let l := (List.range a).map (evaluate x)
  (List.range x.1).map fun i => (List.range x.1).map fun j =>
    (l.map fun r => read r i j).sum

variable {n b a : ℕ} (W : Matrix (Fin n) (Fin n) ℚ)

theorem identity_eq : identity n = table (1 : Matrix (Fin n) (Fin n) ℚ) := by
  simp only [identity,table,tabulate_eq,List.ofFn_injective.eq_iff]
  funext i
  apply congrArg List.ofFn
  funext j
  simp only [Matrix.one_apply,Fin.ext_iff]

theorem next_eq (k : ℕ) :
    next n (table W) (k,table (term W k)) = table (term W (k+1)) := by
  simp only [next,table,tabulate_eq,Deletion.Metric.read,lookup,List.sum_ofFn]
  conv => rhs; rw [term]
  simp only [List.ofFn_injective.eq_iff]
  funext i
  apply congrArg List.ofFn
  funext j
  simp only [Matrix.of_apply,Matrix.mul_apply]

theorem table_bound (hb : ∀ i j, Bits b (W i j)) :
    (encTable (table W)).length ≤ capacity n b := by
  refine length_encList_le_mul encVec List.length_ofFn.le ?_
  intro r hr
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
  refine length_encList_le_mul encRat List.length_ofFn.le ?_
  intro q hq
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hq
  exact RuntimeThreshold.encoded_bits (hb i j)

theorem iterate_eq (hb : ∀ k < a, ∀ i j, Bits b (term W k i j)) (k : ℕ) (hk : k < a) :
    (step (n,b,table W))^[k] (0,identity n) = (k,table (term W k)) := by
  induction k with
  | zero => rw [Function.iterate_zero_apply,term,identity_eq]
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih (by omega)]
    simp only [step,next_eq,ite_eq_left (table_bound _ (hb _ hk))]

theorem sum_eq (hb : ∀ k < a, ∀ i j, Bits b (term W k i j)) :
    sum (n,b,table W) a = table (series W a) := by
  have h : (List.range a).map (evaluate (n,b,table W)) =
      (List.range a).map fun k => table (term W k) := by
    apply List.map_congr_left
    intro k hk
    rw [evaluate,iterate_eq W hb k (List.mem_range.mp hk)]
  simp only [sum,h,List.map_map,Function.comp_def]
  rw [tabulate_eq]
  simp only [table,List.ofFn_injective.eq_iff]
  funext i
  rw [tabulate_eq]
  apply congrArg List.ofFn
  funext j
  simp only [Deletion.Metric.read,lookup,series,Matrix.sum_apply]
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range]

end ThinTrees.Runtime.Series
