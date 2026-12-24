module

public import ThinTrees.RuntimeEllipsoidHistory
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

@[expose] public section

/-! # Recording tree columns in polynomial bit time

A label is a membership word in edge order. The adaptive loop checks
the exact target before asking for the next tree. It stores at most
one word of length at most the dimension per iteration, including on
inputs on which the signed rounder has no correctness guarantee.
-/

namespace ThinTrees.RuntimeEllipsoid
open Turing.MultiTapeTM ComputableInPolyTime
open Marginal (QVector Label checkedEllipsoid)

abbrev Labels := List (List Bool)
abbrev encLabels := encList encBits

def label {m : ℕ} (T : Label m) := List.ofFn fun i => decide (i ∈ T)

def indicator (w : List Bool) : Vec := w.map fun b => if b then 1 else 0

def rowNormal (x : Vec) (w : List Bool) : Vec :=
  ((indicator w).zip x).map fun a => a.1 - a.2

def matchesTarget (x : Vec) (w : List Bool) : Bool := indicator w == x

def stopped (x : Vec) (A : Labels) : Bool := A.any (matchesTarget x)

def width (q : ℚ) := max q.num.natAbs.size q.den.size

def bits (x : Vec) := x.foldl (fun k q => max k (width q)) 0

def count (x : Vec) : ℕ := (x.length + (bits x + 1) + 2)^34

def record (x : Vec) (round : Vec → List Bool) (A : Labels) : Labels :=
  if stopped x A then A else
    let c := ask x.length (bits x + 1) (A.map (rowNormal x))
    (round c).take x.length :: A

def collect (x : Vec) (round : Vec → List Bool) : Labels :=
  (record x round)^[count x] []

section Correctness
variable {m : ℕ}

theorem label_injective : Function.Injective (label (m := m)) := by
  intro s t h
  ext i
  have hi := congrFun (List.ofFn_inj.mp h) i
  simpa using hi

theorem indicator_label (T : Label m) :
    indicator (label T) = List.ofFn fun i => if i ∈ T then (1 : ℚ) else 0 := by
  simp only [indicator,label,List.map_ofFn,Function.comp_def,decide_eq_true_eq]

theorem rowNormal_label (x : QVector m) (T : Label m) :
    rowNormal (List.ofFn x) (label T) = List.ofFn (Marginal.normal x T) := by
  rw [rowNormal, indicator_label, zip_fn, List.map_ofFn]
  rfl

theorem matchesTarget_label (x : QVector m) (T : Label m) :
    matchesTarget (List.ofFn x) (label T) = true ↔ Marginal.normal x T = 0 := by
  rw [matchesTarget, beq_iff_eq, indicator_label, List.ofFn_inj]
  simp only [funext_iff,Marginal.normal,Pi.zero_apply,sub_eq_zero]

theorem stopped_spec (x : QVector m) (A : List (Label m)) :
    stopped (List.ofFn x) (A.map label) = true ↔ ∃ T ∈ A, Marginal.normal x T = 0 := by
  simp [stopped, List.any_map, matchesTarget_label]

private theorem fold_width_le (x : Vec) (i b : ℕ) :
    x.foldl (fun k q => max k (width q)) i ≤ b ↔ i ≤ b ∧ ∀ q ∈ x, width q ≤ b := by
  induction x generalizing i with
  | nil => simp
  | cons a xs ih => simp [ih, max_le_iff, and_assoc]

theorem bits_spec (x : QVector m) : bits (List.ofFn x) = Marginal.bits x := by
  apply le_antisymm
  · rw [bits, fold_width_le]
    refine ⟨Nat.zero_le _,fun q hq => ?_⟩
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
    exact Finset.le_sup (f := fun i => width (x i)) (Finset.mem_univ i)
  · have h := (fold_width_le (List.ofFn x) 0 (bits (List.ofFn x))).mp le_rfl
    exact Finset.sup_le fun i _ => h.2 _ (List.mem_ofFn.mpr ⟨i,rfl⟩)

theorem count_spec (x : QVector m) :
    count (List.ofFn x) = Marginal.limit checkedEllipsoid x := by
  rw [count, List.length_ofFn, bits_spec]
  rfl

variable {round : Vec → List Bool} {r : QVector m → Label m}
    (h : ∀ c, round (List.ofFn c) = label (r c))

include h

theorem record_spec (x : QVector m) (t : ℕ) :
    (record (List.ofFn x) round)^[t] [] =
      (Marginal.collect checkedEllipsoid x r t).map label := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, record, Marginal.collect]
    let A := Marginal.collect checkedEllipsoid x r t
    have hrows : (A.map label).map (rowNormal (List.ofFn x)) =
        (A.map (Marginal.normal x)).map List.ofFn := by
      rw [List.map_map,List.map_map]
      exact List.map_congr_left fun i _ => rowNormal_label _ _
    simp only [stopped_spec, List.length_ofFn, bits_spec]
    split
    · rfl
    · rw [hrows, ask_spec, h, List.map_cons]
      rw [List.take_of_length_le (by simp [label])]

theorem collect_spec (x : QVector m) :
    collect (List.ofFn x) round =
      (Marginal.collect checkedEllipsoid x r (Marginal.limit checkedEllipsoid x)).map label := by
  rw [collect, count_spec]
  exact record_spec h _ _

end Correctness

section Time

variable {X : Type} {enc : X ↪ List Bool} {x : X → Vec} {w : X → List Bool}
    {A : X → Labels} {f : X → Vec → List Bool}

theorem indicator_time : ComputableInPolyTime indicator encBits encVec :=
  (ComputableInPolyTime.map (encA := encBool) (encB := encRat) (f := fun b : Bool => if b then (1 : ℚ) else 0)
    (of_finite _)).comp (bits_encList_polyTime encBool).1

theorem rowNormal_time (hx : ComputableInPolyTime x enc encVec)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun i => rowNormal (x i) (w i)) enc encVec :=
  rat_sub.map.comp ((zip encRat encRat).comp ((indicator_time.comp hw).prod hx))

theorem matchesTarget_time (hx : ComputableInPolyTime x enc encVec)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun i => matchesTarget (x i) (w i)) enc encBool :=
  ComputableInPolyTime.beq (indicator_time.comp hw) hx

theorem stopped_time (hx : ComputableInPolyTime x enc encVec)
    (hA : ComputableInPolyTime A enc encLabels) :
    ComputableInPolyTime (fun i => stopped (x i) (A i)) enc encBool :=
  anyWithInput (test := fun i => matchesTarget (x i)) hA
    (matchesTarget_time (hx.comp (fst _ _)) (snd _ _))

theorem width_time : ComputableInPolyTime width encRat encUnary :=
  unary_max.comp ((binary_size.comp (intBin_natAbs.comp rat_num)).prod (binary_size.comp rat_den))

theorem bits_time : ComputableInPolyTime bits encVec encUnary := by
  have hstep := unary_max.comp ((fst encUnary encRat).prod (width_time.comp (snd _ _)))
  refine foldl_inv (step := fun k q => max k (width q))
    (encA := encRat) id' (const 0) hstep
    (fun z k => k ≤ (encVec z).length) (fun _ => Nat.zero_le _) ?_
    (encoding_length encVec).polyBounded (fun z k h => by simpa using h)
  intro z k q hq hk
  have hlen := List.le_sum_of_mem
    ((List.mem_map (f := fun a => (encRat a).length)).mpr ⟨q,hq,rfl⟩)
  refine max_le hk (le_trans ?_ (hlen.trans (sum_length_le_length_encList encRat z)))
  rw [width,length_encRat]
  omega

theorem count_time : ComputableInPolyTime count encVec encUnary :=
  (unary_pow 34).comp (unary_add'
    (unary_add' (length_list encRat) (unary_add' bits_time (const 1))) (const 2))

theorem record_time (hx : ComputableInPolyTime x enc encVec)
    (hf : ComputableInPolyTime (fun p : X × Vec => f p.1 p.2) (encProd enc encVec) encBits) :
    ComputableInPolyTime (fun p : X × Labels => record (x p.1) (f p.1) p.2)
      (encProd enc encLabels) encLabels := by
  have hfst := fst enc encLabels
  have hA := snd enc encLabels
  have hz := hx.comp hfst
  have hm := length_list' hz
  have hrows := mapWithInput (f := fun i : X × Labels => rowNormal (x i.1)) hA
    (rowNormal_time (hz.comp (fst _ _)) (snd _ _))
  have hc := ask_time hm (unary_add' (bits_time.comp hz) (const 1)) hrows
  have hT := bitsTakeWithInput (hf.comp (hfst.prod hc)) hm
  exact (stopped_time hz hA).ite hA (cons' hT hA)

theorem collect_time (hx : ComputableInPolyTime x enc encVec)
    (hf : ComputableInPolyTime (fun p : X × Vec => f p.1 p.2) (encProd enc encVec) encBits) :
    ComputableInPolyTime (fun i => collect (x i) (f i)) enc encLabels := by
  have hg := (unary_add' (unary_mul' (const 2) (length_list' hx)) (const 1)).polyBounded
  refine iterateWith_of_bounded_growth (step := fun i => record (x i) (f i))
    id' (count_time.comp hx) (const []) (record_time hx hf) hg ?_
  intro i ls
  simp only [record]
  split
  · exact Nat.le_add_right _ _
  · simp only [encLabels,length_encList,List.map_cons,List.sum_cons,encBits_apply]
    rw [Nat.add_comm]
    exact Nat.add_le_add_left (Nat.add_le_add_right
      (Nat.mul_le_mul_left 2 (List.length_take_le _ _)) _) _

end Time
end ThinTrees.RuntimeEllipsoid
