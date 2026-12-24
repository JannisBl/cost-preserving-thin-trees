module

public import ThinTrees.ExecFacePeel

@[expose] public section

/-! # Coloring the residual centers in the reverse vertex order -/

namespace ThinTrees.Runtime.Centers
open Turing.MultiTapeTM ComputableInPolyTime
open Deletion (encIds encPairs)
open Deletion.Round (ids ids_range)
open LeafLP (encPair)
open Form.Prices.Center (unused paint neighbors)
open Finset

abbrev Palette := Disk × ℕ
abbrev encPalette := encProd encDisk encUnary
abbrev Colors := List (ℕ × ℕ)
abbrev encPick := encProd (encProd encPalette encPairs) encUnary

def available (p : Palette) (b : Colors) (i : ℕ) :=
  (List.range p.2).filter fun c =>
    !(b.any fun r => near p.1 i r.1 && decide (r.2 = c))

def color (p : Palette) (b : Colors) (i : ℕ) :=
  (i,(available p b i).headD 0) :: b

def assign (p : Palette) (l : List ℕ) := l.foldr (fun i b => color p b i) []

theorem available_time : ComputableInPolyTime (fun p => available p.1.1 p.1.2 p.2)
    encPick encIds := by
  have h := fst encPick encUnary
  have hs := fst (encProd encPick encUnary) encPair
  have hr := snd (encProd encPick encUnary) encPair
  have hw := bool_and' (near_time hs.fst'.fst'.fst'.fst' hs.fst'.snd' hr.fst')
    (hr.snd'.decide_eq' hs.snd')
  have ha := anyWith hw id' h.fst'.snd'
  exact filterWith (bool_not.comp ha) id'
    (range.comp (fst (encProd encPalette encPairs) encUnary).fst'.snd')

theorem color_time : ComputableInPolyTime (fun p => color p.1.1 p.1.2 p.2)
    encPick encPairs := by
  have h := id' (encIn := encPick)
  exact cons' (h.snd'.prod ((headD 0 (encA := encUnary)).comp available_time)) h.fst'.snd'

theorem color_le (p : Palette) (b : Colors) (i : ℕ) : (available p b i).headD 0 ≤ p.2 := by
  cases h : available p b i with
  | nil => exact Nat.zero_le _
  | cons c cs =>
    have hc : c ∈ available p b i := by rw [h];simp
    exact (List.mem_range.mp (List.mem_filter.mp hc).1).le

theorem assign_time {X : Type} {enc : X ↪ List Bool} {p : X → Palette} {l : X → List ℕ}
    (hp : ComputableInPolyTime p enc encPalette) (hl : ComputableInPolyTime l enc encIds) :
    ComputableInPolyTime (fun x => assign (p x) (l x)) enc encPairs := by
  have hk := unary_succ.comp (unary_mul' (const 2) (snd encDisk encUnary))
  refine scan_time (step := color) hp hl hk color_time ?_
  intro y b i
  simp only [color,length_encList,List.map_cons,List.sum_cons,length_encProd,encUnary_apply,
    List.length_replicate,Function.comp_def]
  have := color_le y b i
  omega

variable {n N : ℕ} {d : Disk} {a : Fin n → Fin n → Bool}

def colored (l : List (Fin n)) (f : Fin n → Fin N) :=
  l.map fun x => (x.val,(f x).val)

theorem available_eq (h : Aligned d a) (l : List (Fin n)) (i : Fin n) (f : Fin n → Fin N) :
    available (d,N) (colored l f) i.val = ids (unused a l.toFinset i f) := by
  have he : unused a l.toFinset i f =
      univ.filter fun c => c ∉ (neighbors a l.toFinset i).image f := by
    ext c
    simp [unused]
  rw [he]
  apply ids_range
  intro c
  simp only [colored,Finset.mem_image,neighbors,mem_filter,List.mem_toFinset]
  simp [h i,Fin.val_inj]

theorem first_eq {B : Finset (Fin N)} (hn : 0 < N) :
    (ids B).headD 0 = (if h : B.Nonempty then B.min' h else ⟨0,hn⟩).val := by
  split
  · exact ids_least B _
  · rename_i hh
    rw [not_nonempty_iff_eq_empty.mp hh]
    simp [ids,Deletion.Round.enum]

theorem assign_eq (h : Aligned d a) (hn : 0 < N) (l : List (Fin n)) (hl : l.Nodup) :
    assign (d,N) (l.map Fin.val) = colored l (paint a hn l) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    change color (d,N) (assign (d,N) (l.map Fin.val)) i.val = _
    rw [ih hl,color,available_eq h,first_eq hn,paint]
    simp only [colored,List.map_cons,Function.update_self]
    congr 1
    refine List.map_congr_left (fun j hj => ?_)
    rw [Function.update_of_ne (show j ≠ i from fun he => hi (he ▸ hj))]

theorem assign_ids (h : Aligned d a) (hn : 0 < N) (B : Finset (Fin n)) :
    assign (d,N) (ids B) = colored (B.sort (· ≤ ·)) (paint a hn (B.sort (· ≤ ·))) := by
  rw [ids_sorted]
  exact assign_eq h hn _ (Finset.sort_nodup _ _)

end ThinTrees.Runtime.Centers
