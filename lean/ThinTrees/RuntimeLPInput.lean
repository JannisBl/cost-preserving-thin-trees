module

public import ThinTrees.RuntimeRAMDefs
public import ThinTrees.RuntimeBounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

@[expose] public section

/-! # Dense rational LPs as ordinary binary inputs

A list of rows, a right hand side, and a cost vector are enough to run the
same LP machine in every dimension. We pad on the left by one dummy row and
column, just as in Layout. Ragged inputs are truncated or zero-filled to the
dimensions of the right hand side and cost vector. This gives the machine a
resource bound on *all* inputs, independently of feasibility.
-/

namespace ThinTrees.DenseLP.Binary
open Machine Turing.MultiTapeTM ComputableInPolyTime
open OAI.Optimization.LinearProgramming.RAM

abbrev Instance := List (List ℚ) × List ℚ × List ℚ
abbrev Answer := List ℚ × List ℚ
abbrev encVec := encList encRat
abbrev encAnswer := encProd encVec encVec
abbrev encInstance := encProd (encList encVec) encAnswer

def rows (z : Instance) := z.2.1.length + 1
def cols (z : Instance) := z.2.2.length + 1

def normalized (z : Instance) : List (List ℚ) :=
  List.replicate (cols z) 0 ::
    (List.range z.2.1.length).map (fun i => 0 ::
      (List.range z.2.2.length).map (fun j => (z.1.getD i []).getD j 0))

def scalars (z : Instance) : List ℚ :=
  (normalized z).flatten ++ (0 :: z.2.1) ++ (0 :: z.2.2)

/-- The RAM resource parameter is a unary counter computed from the binary input.
It already includes the length of the normalized matrix. -/
def size (z : Instance) := rows z + cols z + (encVec (scalars z)).length

theorem rows_time : ComputableInPolyTime rows encInstance encUnary :=
  unary_add' (length_list' (snd (encList encVec) encAnswer).fst') (const 1)

theorem cols_time : ComputableInPolyTime cols encInstance encUnary :=
  unary_add' (length_list' (snd (encList encVec) encAnswer).snd') (const 1)

theorem normalized_time : ComputableInPolyTime normalized encInstance (encList encVec) := by
  have hz := snd (encList encVec) encAnswer
  have hr := length_list' hz.fst'
  have hc := length_list' hz.snd'
  have hrow := listGetDWithInput ((fst (encList encVec) encAnswer).comp
    (fst encInstance encUnary)) (snd encInstance encUnary) []
  have hentry := listGetDWithInput (hrow.comp (fst (encProd encInstance encUnary) encUnary))
    (snd (encProd encInstance encUnary) encUnary) 0
  have hbody := listTabulate (n := fun p : Instance × ℕ => p.1.2.2.length)
    (g := fun p j => (p.1.1.getD p.2 []).getD j 0) (hc.comp (fst encInstance encUnary)) hentry
  exact cons' (replicate cols_time (const 0))
    (listTabulate (g := fun z i => 0 :: (List.range z.2.2.length).map
      (fun j => (z.1.getD i []).getD j 0)) hr (cons' (const 0) hbody))

theorem scalars_time : ComputableInPolyTime scalars encInstance encVec := by
  have hz := snd (encList encVec) encAnswer
  have ha := (flatten encRat).comp normalized_time
  have hab := (listAppend encRat).comp (ha.prod (cons' (const 0) hz.fst'))
  exact (listAppend encRat).comp (hab.prod (cons' (const 0) hz.snd'))

theorem size_time : ComputableInPolyTime size encInstance encUnary :=
  unary_add' (unary_add' rows_time cols_time) ((encoding_length encVec).comp scalars_time)

lemma range_eq_ofFn {α : Type} (n : ℕ) (f : ℕ → α) :
    (List.range n).map f = List.ofFn (fun i : Fin n => f i) := by
  apply List.ext_getElem (by simp)
  intros
  simp

lemma ofFn_getD {α : Type} (l : List α) (a : α) :
    List.ofFn (fun i : Fin l.length => l.getD i.val a) = l := by
  apply List.ext_getElem (by simp)
  intro i _ hi
  simp

theorem exists_data (z : Instance) :
    ∃ (A : Matrix (Fin (rows z)) (Fin (cols z)) ℚ) (b : Fin (rows z) → ℚ)
      (c : Fin (cols z) → ℚ), scalars z = tape A b c := by
  let A : Matrix (Fin (rows z)) (Fin (cols z)) ℚ := Matrix.of
    (Fin.cons (fun _ => 0) (fun i : Fin z.2.1.length =>
      Fin.cons 0 (fun j : Fin z.2.2.length => (z.1.getD i.val []).getD j.val 0)))
  refine ⟨A, Fin.cons 0 (fun i : Fin z.2.1.length => z.2.1.getD i.val 0),
    Fin.cons 0 (fun i : Fin z.2.2.length => z.2.2.getD i.val 0), ?_⟩
  have hm : normalized z = List.ofFn (fun i => List.ofFn (A i)) := by
    unfold normalized
    rw [range_eq_ofFn]
    simp only [rows, List.ofFn_succ]
    congr 1
    · change _ = List.ofFn (fun _ : Fin (cols z) => (0:ℚ))
      rw [List.ofFn_const]
    apply congrArg List.ofFn
    funext i
    change _ = List.ofFn (Fin.cons 0 (fun j : Fin z.2.2.length => (z.1.getD i.val []).getD j.val 0))
    simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, range_eq_ofFn]
  unfold scalars tape OAI.Optimization.LinearProgramming.lpInput
  rw [hm]
  simp only [cols, rows, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, ofFn_getD]

lemma totalBits_le_encoded (l : List ℚ) : totalBits l ≤ (encVec l).length := by
  refine le_trans ?_ (sum_length_le_length_encList encRat l)
  induction l with
  | nil => exact le_rfl
  | cons x l ih =>
    refine Nat.add_le_add ?_ ih
    change ratBits x ≤ (encRat x).length
    rw [length_encRat,ratBits]
    have := log_le_size x.num.natAbs
    have := log_le_size x.den
    omega

theorem input_bound (z : Instance) : totalBits (scalars z) ≤ Machine.input (size z) := by
  have h : totalBits (scalars z) ≤ size z :=
    (totalBits_le_encoded _).trans (Nat.le_add_left _ _)
  apply h.trans
  unfold Machine.input
  exact (show size z ≤ _ from by omega : size z ≤ 3 + (size z+1) + (size z+1)).trans
    (Nat.le_mul_of_pos_left _ (by positivity))

end ThinTrees.DenseLP.Binary
