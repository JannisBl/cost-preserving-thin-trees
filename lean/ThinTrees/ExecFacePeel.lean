module

public import ThinTrees.ExecFacePack

@[expose] public section

/-! # Peeling the first crowded center

Scan every original vertex for an overfull ball. If none exists
the residual set is fixed by all remaining iterations. Only the
residual set is needed for the subsequent color assignment. -/

namespace ThinTrees.Runtime.Centers
open Turing.MultiTapeTM ComputableInPolyTime
open Deletion (encIds)
open Deletion.Round (ids ids_filter ids_range ids_length)
open Form.Prices.Center (peel neighbors crowded)
open Finset

abbrev Peeling := Disk × ℕ × ℕ
abbrev encPeeling := encProd encDisk (encProd encUnary encUnary)

def heavy (p : Peeling) (b : List ℕ) :=
  (List.range p.2.1).filter fun i => decide (p.2.2 ≤ (ball p.1 b i).length)

def dropBall (p : Peeling) (b : List ℕ) :=
  let l := heavy p b
  if l.length = 0 then b else b.filter fun y => !(near p.1 (l.headD 0) y)

def residual (p : Peeling) (b : List ℕ) := (dropBall p)^[p.2.1] b

theorem heavy_time : ComputableInPolyTime (fun p => heavy p.1 p.2)
    (encProd encPeeling encIds) encIds := by
  have hp := fst encPeeling encIds
  have h := fst (encProd encPeeling encIds) encUnary
  have hb := ball_time h.fst'.fst' h.snd' (snd _ _)
  exact filterWith (unary_le' h.fst'.snd'.snd' hb.length_list') id' (range.comp hp.snd'.fst')

theorem dropBall_time : ComputableInPolyTime (fun p => dropBall p.1 p.2)
    (encProd encPeeling encIds) encIds := by
  have h := fst (encProd encPeeling encIds) encUnary
  have hx := (headD 0 (encA := encUnary)).comp heavy_time
  have he := near_time h.fst'.fst' (hx.comp h) (snd _ _)
  have hb := snd encPeeling encIds
  exact ite_decide (heavy_time.length_list'.decide_eq' (const 0)) hb
    (filterWith (bool_not.comp he) id' hb)

theorem filter_size {A : Type} (e : A ↪ List Bool) (f : A → Bool) (l : List A) :
    (encList e (l.filter f)).length ≤ (encList e l).length := by
  simp only [length_encList]
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.filter_cons]
    split <;> simp only [List.map_cons,List.sum_cons] <;> omega

theorem residual_time : ComputableInPolyTime (fun p => residual p.1 p.2)
    (encProd encPeeling encIds) encIds := by
  have hp := fst encPeeling encIds
  refine iterateWith_of_bounded_growth (step := dropBall) hp hp.snd'.fst' (snd _ _) dropBall_time
    (growth := fun _ => 0) (.const 0) ?_
  intro p b
  simp only [dropBall,Nat.add_zero]
  split
  · exact le_rfl
  exact filter_size _ _ _

variable {n N : ℕ} {d : Disk} {a : Fin n → Fin n → Bool}

theorem heavy_eq (h : Aligned d a) (B : Finset (Fin n)) :
    heavy (d,n,N) (ids B) = ids (crowded a N B) := by
  apply ids_range
  intro i
  simp only [ball_eq h,ids_length,decide_eq_true_eq]

theorem drop_eq (h : Aligned d a) (B : Finset (Fin n)) :
    dropBall (d,n,N) (ids B) = if hc : (crowded a N B).Nonempty then
      ids (B \ neighbors a B ((crowded a N B).min' hc)) else ids B := by
  simp only [dropBall,heavy_eq h,ids_length]
  by_cases hc : (crowded a N B).Nonempty
  · rw [dite_eq_left hc,ite_eq_right (ne_of_gt (card_pos.mpr hc)),ids_least _ hc]
    let i := (crowded a N B).min' hc
    have he : B \ neighbors a B i = B.filter (fun j => ¬a j i = true) := by
      ext j
      simp only [mem_sdiff,neighbors,mem_filter]
      tauto
    rw [he]
    apply ids_filter
    intro j
    rw [h]
    simp [i]
  rw [dite_eq_right hc,ite_eq_left (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hc))]

theorem iterate_eq (h : Aligned d a) (B : Finset (Fin n)) (k : ℕ) :
    (dropBall (d,n,N))^[k] (ids B) = ids (peel a N k B).2 := by
  induction k generalizing B with
  | zero => rfl
  | succ k ih =>
    rw [peel]
    by_cases hc : (crowded a N B).Nonempty
    · simp only [hc,↓reduceDIte,Function.iterate_succ_apply,drop_eq h,ih]
    have he : dropBall (d,n,N) (ids B) = ids B := by rw [drop_eq h,dite_eq_right hc]
    simp only [hc,↓reduceDIte,Function.iterate_fixed he]

end ThinTrees.Runtime.Centers
