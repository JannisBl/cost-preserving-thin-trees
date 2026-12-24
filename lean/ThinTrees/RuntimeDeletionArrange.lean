module

public import ThinTrees.RuntimeDeletionScore

@[expose] public section

/-! # Greedy derandomization of the order of the centers

The changing state consists of the remaining centers and a permutation
of all sites. The length guard is inactive on every such state, and
controls arbitrary inputs to the machine, including malformed ones.
-/

namespace ThinTrees.Runtime.Deletion.Round
open Turing.MultiTapeTM ComputableInPolyTime
open Site Site.Demand

abbrev State := List ℕ × List ℕ
abbrev encState := encProd encIds encIds

def atIndex (p : List ℕ) (i : ℕ) := (p.getD i 0 : ℚ)

def exchange (p : List ℕ) (a b : ℕ) :=
  (List.range p.length).map fun i => p.getD (if i = a then b else if i = b then a else i) 0

def next (y : Data) (s : State) : State :=
  if s.1.length = 0 then s else
    let a := first s.1 (score y (radius y) s.1) 0
    let b := first s.1 (atIndex s.2) 0
    (s.1.filter (fun i => decide (i ≠ a)),exchange s.2 a b)

def capacity (d : ℕ) := 2*(d*(2*d+1)) + 1 + d*(2*d+1)

def step (y : Data) (s : State) : State :=
  let q := next y s
  if (encState q).length ≤ capacity y.1.1 then q else s

def arrange (y : Data) : List ℕ :=
  ((step y)^[(centers y).length] (centers y,List.range y.1.1)).2

variable {d : ℕ}

def perm (π : Equiv.Perm (Fin d)) := List.ofFn fun i => (π i).val

theorem first_perm (S : Finset (Fin d)) (h : S.Nonempty) (π : Equiv.Perm (Fin d)) :
    first (ids S) (atIndex (perm π)) 0 = (Greedy.least S h π).val := by
  obtain ⟨hj,hmin⟩ := Greedy.least_spec S h π
  apply first_eq _ _ _ _ ((mem_ids S _).mpr hj)
  · intro b hb
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
    simp only [atIndex,perm,lookup,Nat.cast_le]
    exact hmin i (mem_enum.mp hi)
  intro b hb he
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
  simp only [atIndex,perm,lookup,Nat.cast_inj,Fin.val_inj,π.injective.eq_iff] at he
  exact (congrArg Fin.val he).le

theorem exchange_spec (π : Equiv.Perm (Fin d)) (a b : Fin d) :
    exchange (perm π) a.val b.val = perm (π * Equiv.swap a b) := by
  simp only [exchange,perm,List.length_ofFn,tabulate_eq,Fin.val_inj]
  congr 1
  funext i
  simp only [Equiv.Perm.mul_apply,Equiv.swap_apply_def]
  split_ifs <;> rw [lookup]

theorem erase_spec (S : Finset (Fin d)) (a : Fin d) :
    (ids S).filter (fun i => decide (i ≠ a.val)) = ids (S.erase a) := by
  rw [show S.erase a = S.filter (fun i => i ≠ a) by ext; simp [and_comm]]
  exact ids_filter _ _ _ (fun i => by simp [Fin.val_inj])

theorem capacity_bound (S : Finset (Fin d)) (π : Equiv.Perm (Fin d)) :
    (encState (ids S,perm π)).length ≤ capacity d := by
  have hl : (encIds (ids S)).length ≤ d*(2*d+1) := by
    refine length_encList_unary_le (by simpa using Finset.card_le_univ S) ?_
    intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact j.isLt.le
  have hr : (encIds (perm π)).length ≤ d*(2*d+1) := by
    refine length_encList_unary_le List.length_ofFn.le ?_
    intro i hi
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
    exact (π j).isLt.le
  rw [encState,length_encProd,capacity]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hl) _) hr

variable {n m N t : ℕ} {P : Site n m} (M : Demand P N) (A : Tails P t)
  (D : Deleted P) (v : Site.Demand.Vector P)
local notation "C" => M.centers A D
local notation "Y" => data M A D v
local notation "V" => Fin (P.rank+1)

theorem run_spec (k : ℕ) (S : Deleted P) (π : Equiv.Perm V) :
    ((step Y)^[k] (ids S,perm π)).2 =
      perm (Greedy.arrange (Metric.events P D)
        (fun i => (Rounding.windows v i).active C (radius Y))
        (fun i => (Rounding.windows v i).fee (radius Y) (Rounding.fees P t i)) k S π) := by
  induction k generalizing S π with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply,Greedy.arrange]
    split
    · rename_i h
      have hs : S.card ≠ 0 := (Finset.card_pos.mpr h).ne'
      simp only [step,next,ids_length,hs,ite_false,
        first_ids S h _ _ (score_spec M A D v (radius Y) S),first_perm S h,
        exchange_spec,erase_spec]
      rw [show Y.1.1 = P.rank+1 from rfl,ite_eq_left (capacity_bound _ _),ih]
    rename_i h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    have hn : step Y (ids S,perm π) = (ids S,perm π) := by
      simp [step,next,he]
    rw [hn,ih]
    cases k with
    | zero => rfl
    | succ k => rw [Greedy.arrange,dite_eq_right h]

theorem arrange_spec : arrange Y = perm (Rounding.arrange v C D (radius Y) t) := by
  have hp : List.range Y.1.1 = perm (1 : Equiv.Perm V) := by
    rw [show Y.1.1 = P.rank+1 from rfl]
    simpa [perm] using tabulate_eq (P.rank+1) id
  rw [arrange,centers_spec,ids_length,hp,run_spec]; rfl

end ThinTrees.Runtime.Deletion.Round
