module

public import ThinTrees.EdmondsKarpRAM
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

@[expose] public section

/-! # Encoding the sparse closure network for the uniform cut solver

Arcs retain their individual labels in the order of the summands in
`Closure.Arc`. The machine constructs a full row-major table, adding
the binary capacities of parallel arcs. The two unary dimensions count
the explicitly represented vertices and edges. No loop iterates up to
a capacity or its denominator.
-/

namespace ThinTrees.CostLP.IntegerCut.EK.Binary
open ThinTrees.Closure (Arc Node source sink)
open Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Algorithms.WordRAM.EdmondsKarp (encodeFlowInput)
open Cslib.Algorithms.WordRAM.Karger (flattenMatrix)

abbrev Entry := ℕ × ℕ × ℕ
abbrev encEntry := encProd encNat (encProd encNat encNat)
abbrev Instance := ℕ × ℕ × List Entry
abbrev encInstance := encProd encUnary (encProd encUnary (encList encEntry))

def arcNumber (n m : ℕ) : Arc n m ≃ Fin (m+n+(m+m+(n+n))) :=
  (Equiv.sumCongr finSumFinEquiv
    ((Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv)).trans finSumFinEquiv

variable {n m : ℕ}

def entry (H : Data n m) (i : Arc n m) : Entry :=
  ((number n m (H i).1).val, (number n m (H i).2.1).val, (H i).2.2)

def request (H : Data n m) : Instance :=
  (n,m,List.ofFn (fun i => entry H ((arcNumber n m).symm i)))

def total (l : List Entry) (u v : ℕ) : ℕ :=
  (l.map fun a => if a.1 = u then (if a.2.1 = v then a.2.2 else 0) else 0).sum

def count (x : Instance) := x.1 + x.2.1 + 2

def words (x : Instance) : List ℕ :=
  count x :: (x.1+x.2.1+1) :: (x.1+x.2.1) ::
    (List.range (count x * count x)).map
      (fun i => total x.2.2 (i / count x) (i % count x))

theorem total_time {α : Type} {input : α ↪ List Bool} {l : α → List Entry} {u v : α → ℕ}
    (hl : ComputableInPolyTime l input (encList encEntry))
    (hu : ComputableInPolyTime u input encNat) (hv : ComputableInPolyTime v input encNat) :
    ComputableInPolyTime (fun x => total (l x) (u x) (v x)) input encNat := by
  have hx := fst input encEntry
  have ha := snd input encEntry
  unfold total
  refine binary_sum.comp ?_
  apply mapWithInput hl
  exact ite_decide (ha.fst'.decide_eq' (hu.comp hx))
    (ite_decide (ha.snd'.fst'.decide_eq' (hv.comp hx)) ha.snd'.snd' (const 0)) (const 0)

theorem count_time : ComputableInPolyTime count encInstance encUnary :=
  unary_add' (unary_add' (fst _ _) (snd _ _).fst') (const 2)

theorem words_time : ComputableInPolyTime words encInstance (encList encNat) := by
  have hx := snd encUnary (encProd encUnary (encList encEntry))
  have h := unary_add' (fst encUnary (encProd encUnary (encList encEntry))) hx.fst'
  have hi := unary_to_binary.comp (snd encInstance encUnary)
  have hz := fst encInstance encUnary
  have hc := unary_to_binary.comp (count_time.comp hz)
  refine cons' (unary_to_binary.comp count_time)
    (cons' (unary_to_binary.comp (unary_succ.comp h)) (cons' (unary_to_binary.comp h) ?_))
  apply listTabulate (unary_mul' count_time count_time)
  exact total_time (hx.snd'.comp hz) (binary_div' hi hc) (binary_mod' hi hc)

theorem total_request (H : Data n m) (u v : Fin (n+m+2)) :
    total (request H).2.2 u.val v.val = (dense H).cap u v := by
  simp only [total,request,List.map_ofFn,List.sum_ofFn,Function.comp_apply]
  refine ((arcNumber n m).symm.sum_comp (fun i =>
    if (entry H i).1 = u.val then (if (entry H i).2.1 = v.val then (entry H i).2.2 else 0)
    else 0)).trans ?_
  simp only [dense,Cslib.Algorithms.Lean.MaxFlow.Network.reindex,matrix,entry,
    Fin.val_inj,Equiv.eq_symm_apply]

theorem words_request (H : Data n m) : words (request H) = input H := by
  have hs : (dense H).s.val = n + m + 1 := rfl
  have ht : (dense H).t.val = n + m := by
    change n + m + 0 = _
    omega
  rw [words,input,encodeFlowInput,hs,ht]
  apply congrArg (List.cons (n + m + 2))
  apply congrArg (List.cons (n + m + 1))
  apply congrArg (List.cons (n + m))
  apply List.ext_getElem (by simp [request,count])
  intro i _ hi
  simp only [List.getElem_map,List.getElem_range,flattenMatrix,List.getElem_ofFn]
  refine total_request H ⟨i / (n+m+2), ?_⟩ ⟨i % (n+m+2), Nat.mod_lt _ (by omega)⟩

theorem capacity_le (H : Data n m) (i : Arc n m) :
    (H i).2.2 ≤ 2^(encInstance (request H)).length := by
  have hm : entry H i ∈ (request H).2.2 :=
    List.mem_ofFn.mpr ⟨arcNumber n m i,by simp⟩
  have he := SizedListEncoding.length_elem_le (encA := encEntry) (encL := encList encEntry)
    (request H).2.2 (entry H i) hm
  apply (Nat.lt_size_self (H i).2.2).le.trans
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  simp only [length_encProd,encEntry,entry,encNat_apply] at he
  rw [← Nat.size_eq_bits_len]
  simp only [encInstance,encEntry,length_encProd]
  omega

end ThinTrees.CostLP.IntegerCut.EK.Binary
