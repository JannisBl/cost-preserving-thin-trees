module

public import ThinTrees.RuntimeLPInput
public import ThinTrees.RuntimeRAMTrace

@[expose] public section

/-! # Reading the exact primal and dual optimizers

Neither the simulated register count nor the two dummy coordinates are
part of the result. The two returned lists are in precisely the coordinate
order used by the RAM adapter, including when one of the lists is empty.
-/

noncomputable section
namespace ThinTrees.DenseLP.Binary
open Machine Turing.MultiTapeTM ComputableInPolyTime
open OAI.Optimization.LinearProgramming (readVector lpInput)
open OAI.Optimization.LinearProgramming.RAM

def registers (P : Machine) (z : Instance) :=
  BitRAM.run P (size z) (rows z) (cols z) (scalars z)

def block (l : List ℚ) (offset n : ℕ) :=
  (List.range n).map (fun j => l.getD (offset + (j+1)) 0)

def solve (P : Machine) (z : Instance) : Answer :=
  let l := (registers P z).2.2.1
  (block l 0 z.2.2.length, block l (cols z) z.2.1.length)

theorem block_time {α : Type} {enc : α ↪ List Bool} {l : α → List ℚ}
    {offset n : α → ℕ} (hl : ComputableInPolyTime l enc encVec)
    (ho : ComputableInPolyTime offset enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun x => block (l x) (offset x) (n x)) enc encVec :=
  listTabulate (g := fun x j => (l x).getD (offset x + (j+1)) 0) hn
    (listGetDWithInput (hl.comp (fst enc encUnary))
      (unary_add' (ho.comp (fst enc encUnary)) (unary_add' (snd enc encUnary) (const 1))) 0)

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

def vec {α : Type} (v : K → α) :=
  List.ofFn (fun i => v ((Fintype.equivFin K).symm i))

def request (A : Matrix I J ℚ) (b : I → ℚ) (c : J → ℚ) : Instance :=
  (vec (fun i => vec (A i)), vec b, vec c)

def answer (p : (J → ℚ) × (I → ℚ)) : Answer := (vec p.1, vec p.2)

@[simp] lemma vec_length {α : Type} (v : K → α) : (vec v).length = Fintype.card K := by
  simp [vec]

lemma indexed {α : Type} (v : K → α) (fallback : α) (i : Fin (Fintype.card K)) :
    (vec v).getD i.val fallback = v ((Fintype.equivFin K).symm i) := by
  simp [vec, i.isLt]

lemma pack_vec (v : K → ℚ) : List.ofFn (Layout.pack v) = 0 :: vec v := by
  simp only [Layout.pack, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, vec]

variable (P : Machine) (A : Matrix I J ℚ) (b : I → ℚ) (c : J → ℚ)

lemma normalized_request :
    normalized (request A b c) = List.ofFn (fun i => List.ofFn (Layout.coeff A i)) := by
  unfold normalized cols request
  rw [List.ofFn_succ, Layout.coeff_zero]
  simp only [vec_length, range_eq_ofFn]
  congr 1
  · change _ = List.ofFn (fun _ : Fin (Fintype.card J + 1) => (0 : ℚ))
    rw [List.ofFn_const]
  apply congrArg List.ofFn
  funext i
  have h := Layout.coeff_slot A ((Fintype.equivFin I).symm i)
  simp only [Layout.slot, Equiv.apply_symm_apply] at h
  rw [h,pack_vec,indexed]
  simp only [vec, List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.isLt, ↓reduceDIte,
    Option.getD_some]

lemma scalars_request :
    scalars (request A b c) = tape (Layout.coeff A) (Layout.pack b) (Layout.pack c) := by
  rw [scalars,normalized_request, tape, lpInput, pack_vec, pack_vec]
  rfl

theorem registers_request :
    registers P (request A b c) =
      BitRAM.clip (BitRAM.cells P (size (request A b c))) (P.finalState A b c) := by
  have hb := input_bound (request A b c)
  rw [scalars_request] at hb
  unfold registers
  rw [scalars_request]
  have hm : rows (request A b c) = Fintype.card I + 1 := by simp [rows,request]
  have hd : cols (request A b c) = Fintype.card J + 1 := by simp [cols,request]
  rw [hm,hd]
  exact (BitRAM.trajectory P (Nat.succ_pos _) (Nat.succ_pos _)
    (by unfold size; omega) (by unfold size; omega) hb).2

lemma block_clip (u : State ℚ) {offset r : ℕ} (h : offset + Fintype.card K < r) :
    block (BitRAM.clip r u).2.2.1 offset (Fintype.card K) =
      vec (Layout.read (readVector u offset (Fintype.card K + 1)) : K → ℚ) := by
  unfold block vec
  rw [range_eq_ofFn]
  apply congrArg List.ofFn
  funext i
  have hi : offset + (i.val + 1) < r := by omega
  simp [BitRAM.clip, hi,
    Layout.read, Layout.slot, readVector]

/-- The machine output agrees coordinate by coordinate with the solver
used inside the cost, deletion and marginal procedures. -/
theorem solve_request : solve P (request A b c) = answer (P.solution A b c) := by
  have hm : rows (request A b c) = Fintype.card I + 1 := by simp [rows,request]
  have hd : cols (request A b c) = Fintype.card J + 1 := by simp [cols,request]
  have hn := BitRAM.cells_lb P (size (request A b c))
  have h₁ : 0 + Fintype.card J < BitRAM.cells P (size (request A b c)) := by
    unfold size at *; omega
  have h₂ : Fintype.card J + 1 + Fintype.card I < BitRAM.cells P (size (request A b c)) := by
    unfold size at *; omega
  unfold solve
  rw [registers_request, hd]
  simp only [request, vec_length] at *
  exact Prod.ext (block_clip _ h₁) (block_clip _ h₂)

end ThinTrees.DenseLP.Binary
