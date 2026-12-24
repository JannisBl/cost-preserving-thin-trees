module

public import ThinTrees.ExecFaceFold

@[expose] public section

/-! # The greedy packing of separated centers -/

namespace ThinTrees.Runtime.Centers
open Turing.MultiTapeTM ComputableInPolyTime
open Deletion (encIds)
open Deletion.Round (ids ids_filter ids_length)
open Deletion.Metric (Table encTable read read_time)
open Form.Prices.Center (pack neighbors)
open Finset

abbrev Disk := Table × ℚ
abbrev encDisk := encProd encTable encRat

def near (d : Disk) (x y : ℕ) := decide (read d.1 y x ≤ d.2)

def ball (d : Disk) (b : List ℕ) (x : ℕ) := b.filter (near d x)

def push (d : Disk) (b : List ℕ) (x : ℕ) :=
  if (ball d b x).length = 0 then x :: b else b

def greedy (d : Disk) (l : List ℕ) := l.foldr (fun i b => push d b i) []

section Time
variable {X : Type} {enc : X ↪ List Bool} {d : X → Disk} {i j : X → ℕ} {b : X → List ℕ}

theorem near_time (hd : ComputableInPolyTime d enc encDisk)
    (hi : ComputableInPolyTime i enc encUnary) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => near (d x) (i x) (j x)) enc encBool :=
  rat_le' (read_time hd.fst' hj hi) hd.snd'

theorem ball_time (hd : ComputableInPolyTime d enc encDisk)
    (hb : ComputableInPolyTime b enc encIds) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => ball (d x) (b x) (i x)) enc encIds := by
  have ha := fst enc encUnary
  exact filterWith (near_time (hd.comp ha) (hi.comp ha) (snd enc encUnary)) id' hb

theorem push_time : ComputableInPolyTime (fun p => push p.1.1 p.1.2 p.2)
    (encProd (encProd encDisk encIds) encUnary) encIds := by
  have hx := fst (encProd encDisk encIds) encUnary
  have hi := snd (encProd encDisk encIds) encUnary
  have hc := ball_time hx.fst' hx.snd' hi
  exact ite_decide (hc.length_list'.decide_eq' (const 0)) (cons' hi hx.snd') hx.snd'

theorem greedy_time (hd : ComputableInPolyTime d enc encDisk)
    (hb : ComputableInPolyTime b enc encIds) :
    ComputableInPolyTime (fun x => greedy (d x) (b x)) enc encIds := by
  refine scan_time (step := push) hd hb (const 0) push_time ?_
  intro y b i
  unfold push
  split <;> simp only [length_encList,List.map_cons,List.sum_cons,encUnary_apply,
    List.length_replicate] <;> omega
end Time

variable {n : ℕ} {d : Disk} {a : Fin n → Fin n → Bool}

def Aligned (d : Disk) (a : Fin n → Fin n → Bool) : Prop :=
  ∀ x y, near d x.val y.val = a y x

theorem ball_eq (h : Aligned d a) (B : Finset (Fin n)) (i : Fin n) :
    ball d (ids B) i.val = ids (neighbors a B i) :=
  ids_filter _ _ _ fun j => by rw [h i j]

lemma pack_sub (a : Fin n → Fin n → Bool) (l : List (Fin n)) :
    ∀ i ∈ pack a l, i ∈ l := by
  induction l with
  | nil => simp [pack]
  | cons x l ih =>
    intro i hi
    rw [pack] at hi
    dsimp only at hi
    split at hi
    · exact List.mem_cons.mpr (.inr (ih _ hi))
    exact List.mem_cons.mpr ((mem_insert.mp hi).imp_right (ih i))

theorem insert_ids (i : Fin n) (B : Finset (Fin n)) (h : ∀ j ∈ B, i < j) :
    ids (insert i B) = i.val :: ids B := by
  have he : (insert i B).sort (· ≤ ·) = i :: B.sort (· ≤ ·) := by
    apply List.SortedLT.eq_of_mem_iff (Finset.sortedLT_sort _)
    · refine List.sortedLT_iff_pairwise.mpr (List.pairwise_cons.mpr ⟨?_,
        List.sortedLT_iff_pairwise.mp B.sortedLT_sort⟩)
      simpa using h
    intro j
    simp
  rw [ids_sorted,he,List.map_cons,ids_sorted]

theorem greedy_eq (h : Aligned d a) (l : List (Fin n)) (hs : l.Pairwise (· < ·)) :
    greedy d (l.map Fin.val) = ids (pack a l) := by
  induction l with
  | nil => simp [greedy,ids,Deletion.Round.enum,pack]
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := List.pairwise_cons.mp hs
    change push d (greedy d (l.map Fin.val)) x.val = _
    rw [ih hl,push,ball_eq h,ids_length,pack]
    by_cases hn : (neighbors a (pack a l) x).Nonempty
    · simp only [hn,ne_of_gt (card_pos.mpr hn),↓reduceIte]
    rw [ite_eq_left (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hn)),ite_eq_right hn]
    exact (insert_ids x _ (fun j hj => hx _ (pack_sub a l j hj))).symm

theorem greedy_ids (h : Aligned d a) (B : Finset (Fin n)) :
    greedy d (ids B) = ids (pack a (B.sort (· ≤ ·))) := by
  rw [ids_sorted]
  exact greedy_eq h _ (List.sortedLT_iff_pairwise.mp B.sortedLT_sort)

end ThinTrees.Runtime.Centers
