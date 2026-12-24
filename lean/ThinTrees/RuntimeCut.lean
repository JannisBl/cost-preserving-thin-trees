module

public import ThinTrees.RuntimeCutInput
public import ThinTrees.RuntimeWord
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

@[expose] public section

/-! # A binary machine for integer minimum cuts

The input is an arc list. All parallel arcs are summed before running
Edmonds–Karp. We read the vertex and edge masks directly out of the final
memory, retaining the precise source shore used by the recursive searches.
-/

namespace ThinTrees.CostLP.IntegerCut.EK.Binary
open Turing.MultiTapeTM ComputableInPolyTime Runtime.Word
open Cslib.Algorithms.WordRAM.EdmondsKarp (ekCutAddr)
open Cslib.Algorithms.Lean.MaxFlow (Network)
open Cslib.WordRAM (inputFits_of_length_encList_le)

variable (U : UniformProgram)

def width (x : Instance) :=
  wordWidth (x.1 + x.2.1 + (encInstance x).length) + (encList encNat (words x)).length

def final (x : Instance) :=
  simulate U.prog (width x) (stepBound U.C (x.1 + x.2.1)) (words x)

def label (x : Instance) (j : ℕ) :=
  decide (cell (final U x) (ekCutAddr (count x) j) < count x)

def solve (x : Instance) :=
  ((List.range x.1).map (label U x), (List.range x.2.1).map (fun j => label U x (x.1 + j)))

abbrev encAnswer := encProd encBits encBits

theorem final_time : ComputableInPolyTime (final U) encInstance encConfig := by
  have hs := unary_add' (fst encUnary (encProd encUnary (encList encEntry)))
    (snd encUnary (encProd encUnary (encList encEntry))).fst'
  have hw : ComputableInPolyTime width encInstance encUnary :=
    unary_add' (wordWidth_poly.unary.comp (unary_add' hs (encoding_length encInstance)))
      ((encoding_length (encList encNat)).comp words_time)
  exact simulate_time U.prog hw ((stepBound_poly U.C).unary.comp hs) words_time
    (fun x => inputFits_of_length_encList_le (Nat.le_add_left _ _))

theorem label_time {α : Type} {ei : α ↪ List Bool} {x : α → Instance} {j : α → ℕ}
    (hx : ComputableInPolyTime x ei encInstance) (hj : ComputableInPolyTime j ei encUnary) :
    ComputableInPolyTime (fun a => label U (x a) (j a)) ei encBool := by
  have hn := count_time.comp hx
  have hsq := unary_mul' hn hn
  have ha := unary_add' (unary_add' (unary_add' (const 4) hsq) hsq) hj
  exact binary_lt' (cell_time ((final_time U).comp hx) (unary_to_binary.comp ha))
    (unary_to_binary.comp hn)

theorem solve_time : ComputableInPolyTime (solve U) encInstance encAnswer := by
  have hn := fst encUnary (encProd encUnary (encList encEntry))
  have hm := (snd encUnary (encProd encUnary (encList encEntry))).fst'
  have hx := fst encInstance encUnary
  have hj := snd encInstance encUnary
  exact (mapToBitsWithInput (f := label U) (range.comp hn) (label_time U hx hj)).prod
    (mapToBitsWithInput (f := fun x j => label U x (x.1 + j)) (range.comp hm)
      (label_time U hx (unary_add' (hn.comp hx) hj)))

variable {n m : ℕ}

def answer (C : Closure.Cut n m) :=
  (List.ofFn fun i => decide (i ∈ C.1), List.ofFn fun j => decide (j ∈ C.2))

theorem solve_request (H : Data n m) :
    solve U (request H) = answer (edmondsKarp.solve H) := by
  obtain ⟨_,y,t,hr,hh,ht,_,he⟩ := U.runs H (capacity_le H)
    (show _ ≤ width (request H) from Nat.le_add_right _ _)
  have hm : cell (final U (request H)) = y.mem := by
    unfold final
    rw [words_request]
    exact simulate_mem U.prog hr hh ht
  rw [← he]
  unfold solve answer label
  simp only [hm]
  simp only [request,count]
  apply Prod.ext
  · apply List.ext_getElem (by simp)
    intro i hi hi'
    have h : i < n := by simpa using hi
    have ha : (number n m (Closure.vertex ⟨i,h⟩)).val = i := rfl
    simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn,readout,decode,
      restrict,Network.cutOfReindex,Finset.mem_filter,
      Finset.mem_univ,true_and,outputSide,ha]
  · apply List.ext_getElem (by simp)
    intro i hi hi'
    have h : i < m := by simpa using hi
    have ha : (number n m (Closure.edge ⟨i,h⟩)).val = n+i := rfl
    simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn,readout,decode,
      restrict,Network.cutOfReindex,Finset.mem_filter,
      Finset.mem_univ,true_and,outputSide,ha]

theorem minimum_cut :
    Runtime.RunsInPolyTime encInstance encAnswer (solve U) ∧
    ∀ {n m} (H : Data n m), solve U (request H) = answer (edmondsKarp.solve H) :=
  ⟨Runtime.runs_iff.mpr (solve_time U), solve_request U⟩

end ThinTrees.CostLP.IntegerCut.EK.Binary
