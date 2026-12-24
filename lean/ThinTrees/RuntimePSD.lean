module

public import ThinTrees.RuntimePSDTime

@[expose] public section

/-! # Exact symmetric elimination on a multitape machine

For every supplied pivot order, the machine returns precisely the
optional witness of the rational elimination proof. In particular,
the identity order gives a fixed machine independent of dimension. -/

namespace ThinTrees.RuntimePSD
open ThinTrees.Runtime RuntimeDet Optimization.Symmetric Matrix
open Turing.MultiTapeTM ComputableInPolyTime

variable (P : DenseLP.Machine) {n : ℕ} {A B : Square n} {s : Finset (Fin n)}

def output (v : Option (Vec n)) : Mat := v.toList.map List.ofFn

lemma traversal (l : List (Fin n)) (h : Stage A s B) (hb : B.IsHermitian) :
    read P (pack A) ((step P (pack A))^[l.length] (maskOf s,l.map Fin.val)) =
      output ((eliminate l B).map (back A s)) := by
  induction l generalizing s B with
  | nil => simp [read,output,eliminate]
  | cons i l ih =>
    let q := (maskOf s,i.val::l.map Fin.val)
    have length_eq : (pack A).length = n := List.length_ofFn
    have he : step P (pack A) q =
        if B i i < 0 then q else if B i i = 0 then
          if (hits P (pack A) (maskOf s) i.val (l.map Fin.val)).isEmpty then
            (maskOf s,l.map Fin.val) else q
        else (maskOf (insert i s),l.map Fin.val) := by
      simp only [q,step,List.headD_cons,List.isEmpty_cons,List.tail_cons,Bool.false_eq_true,
        ite_false,entry_eq P h,Augmentation.proposal_mask]
      rfl
    rw [List.map_cons,List.length_cons,eliminate]
    by_cases hn : B i i < 0
    · rw [ite_eq_left hn] at he
      rw [Function.iterate_fixed he,ite_eq_left hn]
      simp only [q,read,List.headD_cons,List.isEmpty_cons,Bool.false_eq_true,ite_false,
        entry_eq P h,ite_eq_left hn,length_eq,unit_eq,reconstruct_eq P h]
      rfl
    rw [ite_eq_right hn] at he ⊢
    by_cases hz : B i i = 0
    · rw [ite_eq_left hz] at he ⊢
      have hs := hits_eq P h i l
      cases hf : l.find? (fun j => decide (B i j ≠ 0)) with
      | none =>
        rw [hf,Option.map_none] at hs
        have hem : hits P (pack A) (maskOf s) i.val (l.map Fin.val) = [] :=
          List.head?_eq_none_iff.mp hs
        simp only [hem,List.isEmpty_nil,ite_true] at he
        rw [Function.iterate_succ_apply,he]
        exact ih h hb
      | some j =>
        rw [hf,Option.map_some] at hs
        have hh : (hits P (pack A) (maskOf s) i.val (l.map Fin.val)).isEmpty = false := by
          cases hx : hits P (pack A) (maskOf s) i.val (l.map Fin.val) <;> simp_all only
            [List.head?_nil,List.isEmpty_cons,reduceCtorEq]
        rw [hh,ite_eq_right (by decide : ¬ false = true)] at he
        rw [Function.iterate_fixed he]
        have hh' : (hits P (pack A) (maskOf s) i.val (l.map Fin.val)).headD 0 = j.val := by
          rw [List.headD_eq_head?,hs]; rfl
        simp only [q,read,List.headD_cons,List.tail_cons,List.isEmpty_cons,Bool.false_eq_true,
          ite_false,entry_eq P h,ite_eq_right hn,hh',length_eq,off_eq,reconstruct_eq P h]
        rfl
    rw [ite_eq_right hz] at he ⊢
    rw [Function.iterate_succ_apply,he,ih (h.insert_pivot hb hz) (schur_symmetric hb i)]
    cases eliminate l (schur B i) <;> simp only [Option.map_none,Option.map_some,h.lift_eq hz]

lemma run_eq (l : List (Fin n)) (ha : A.IsHermitian) :
    run P (pack A,l.map Fin.val) = output (eliminate l A) := by
  have hs : maskOf (∅ : Finset (Fin n)) = List.replicate n false := by simp [maskOf]
  have hback : back A ∅ = id := by
    funext w
    symm
    exact ((initial A).unique w w).mpr (by simp)
  simpa only [run,List.length_map,show (pack A).length = n from List.length_ofFn,
    hs,hback,Option.map_id_fun,id_eq] using traversal P l (initial A) ha

def check (A : Mat) := run P (A,List.range A.length)

theorem check_time : RunsInPolyTime encMat encMat (check P) :=
  runs_iff.mpr ((run_time P).comp (id'.prod (range.comp (length_list DenseLP.Binary.encVec))))

theorem check_spec (A : Square n) (ha : (realMatrix A).IsHermitian) :
    (check P (pack A) = [] ∧ (realMatrix A).PosSemidef) ∨
    ∃ v : Vec n, check P (pack A) = [List.ofFn v] ∧
      realVector v ⬝ᵥ (realMatrix A) *ᵥ realVector v < 0 := by
  have hs : A.IsHermitian := by
    ext i j
    simpa [realMatrix, Matrix.map_apply] using ha.apply i j
  have he : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem (by simp)
    intros
    simp
  have ht := RationalPSD.spec (List.finRange n) List.mem_finRange A ha
  rw [check,show (pack A).length = n by simp [pack],← he,run_eq P _ hs]
  cases h : eliminate (List.finRange n) A with
  | none => rw [h] at ht; exact Or.inl ⟨rfl,ht⟩
  | some v => rw [h] at ht; exact Or.inr ⟨v,rfl,ht⟩

end ThinTrees.RuntimePSD
