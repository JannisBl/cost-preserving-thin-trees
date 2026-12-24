module

public import ThinTrees.RuntimeInitial
public import ThinTrees.RuntimeRepackSigning
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

@[expose] public section

/-! # Guarded face controller

Begin at the full initial packing. Each request either stops the
controller or supplies the quotient data and simultaneous signing
query. A rejected proposal leaves the old trees in place and stops
all further calls. The size check on the encoded packing is automatic
for valid fixed-width masks. It bounds storage on other inputs too.
-/

namespace ThinTrees.Runtime.Face
open Turing.MultiTapeTM ComputableInPolyTime
open Marginal CostLP.IntegerCut.EK Discrepancy

abbrev Trees := List (List Bool)
abbrev encTrees := encList encBits
abbrev Generator := Point × Trees → Option Repacking.Request
abbrev State := Bool × Trees
abbrev encState := encProd encBool encTrees

def Fast (gen : Generator) :=
  RunsInPolyTime (encProd encPoint encTrees) (encSilentOption Repacking.encSigned) gen

variable (U : UniformProgram) (S : PolySigning) (gen : Generator)

def propose (p : Point) (l : Trees) :=
  (gen (p,l)).elim [] (Repacking.signed U S)

def choose (l r : Trees) : State :=
  if 0 < r.length ∧ l.length ≤ 4*r.length ∧ 2*r.length ≤ l.length ∧
      (encTrees r).length ≤ (encTrees l).length then
    (false,r)
  else (true,l)

def step (p : Point) (s : State) :=
  if s.1 || decide (s.2.length ≤ 1) then (true,s.2)
  else choose s.2 (propose U S gen p s.2)

def run (p : Point) :=
  ((step U S gen p)^[Nat.log 2 p.2.length] (false,InitialPacking.run U p)).2.headD []

theorem choose_time : ComputableInPolyTime (fun p : Trees × Trees => choose p.1 p.2)
    (encProd encTrees encTrees) encState := by
  have hl := fst encTrees encTrees
  have hr := snd encTrees encTrees
  have ht := hl.length_list'
  have hu := hr.length_list'
  have hw := encoding_length encTrees
  have h := decide_and (unary_lt' (const 0) hu) (decide_and
    (unary_le' ht (unary_mul' (const 4) hu)) (decide_and
      (unary_le' (unary_mul' (const 2) hu) ht) (unary_le' (hw.comp hr) (hw.comp hl))))
  exact ite_decide h ((const false).prod hr) ((const true).prod hl)

theorem propose_time (hg : Fast gen) :
    ComputableInPolyTime (fun p : Point × Trees => propose U S gen p.1 p.2)
      (encProd encPoint encTrees) encTrees :=
  optionElimWithInput (body := fun _ => Repacking.signed U S) (runs_iff.mp hg)
    (const []) ((Repacking.signed_time U S).comp (snd _ _))

theorem step_time (hg : Fast gen) :
    ComputableInPolyTime (fun p : Point × State => step U S gen p.1 p.2)
      (encProd encPoint encState) encState := by
  have hx := fst encPoint encState
  have hs := snd encPoint encState
  have hh := bool_or' hs.fst' (unary_le' hs.snd'.length_list' (const 1))
  have hr := (propose_time U S gen hg).comp (hx.prod hs.snd')
  exact hh.ite ((const true).prod hs.snd') (choose_time.comp (hs.snd'.prod hr))

theorem step_le (p : Point) (s : State) :
    (encState (step U S gen p s)).length ≤ (encState s).length := by
  have h (x : State) : (encState x).length = 2*1+1+(encTrees x.2).length := by
    rw [encState,length_encProd]
    cases x.1 <;> rfl
  rw [h,h,step]
  split
  · exact le_rfl
  unfold choose
  split
  · rename_i hh; exact Nat.add_le_add_left hh.2.2.2 _
  exact le_rfl

theorem run_time (hg : Fast gen) : RunsInPolyTime encPoint encBits (run U S gen) := by
  have hn := unary_log_two.comp (snd encGraphData (encList encRat)).length_list'
  have hi := (const (encOut := encBool) false).prod (InitialPacking.run_time U)
  have h := iterateWith_of_bounded_growth (step := step U S gen) id' hn hi
    (step_time U S gen hg) (.const 0) (step_le U S gen)
  exact runs_iff.mpr ((headD []).comp h.snd')

variable {n m t r : ℕ} {G : Graph (n+1) m} {z : QVector m}

def trees (T : Pack G (real z) t) := List.ofFn fun i => maskOf (T i).val

@[simp] theorem trees_length (T : Pack G (real z) t) : (trees T).length = t := List.length_ofFn

@[simp] theorem trees_first (T : Pack G (real z) t) (ht : 0 < t) :
    (trees T).headD [] = maskOf (T ⟨0,ht⟩).val := by
  cases t with
  | zero => omega
  | succ t => simp [trees,List.ofFn_succ]

theorem trees_size (T : Pack G (real z) t) : (encTrees (trees T)).length = t*(2*m+1) := by
  rw [encTrees,length_encList_of_forall _ _ (k := m) ?_,trees_length]
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  exact mask_length _

theorem choose_eq (T : Pack G (real z) t) (A : Pack G (real z) r) :
    choose (trees T) (trees A) =
      if 0 < r ∧ t ≤ 4*r ∧ 2*r ≤ t then (false,trees A) else (true,trees T) := by
  simp only [choose,trees_length,trees_size]
  split
  · rename_i h
    rw [ite_eq_left ⟨h.1,h.2.1,h.2.2.1⟩]
  rename_i h
  rw [ite_eq_right (fun hh => h ⟨hh.1,hh.2.1,hh.2.2,
    Nat.mul_le_mul_right _ (by omega)⟩)]

theorem stopped (p : Point) (l : Trees) (k : ℕ) :
    (step U S gen p)^[k] (true,l) = (true,l) :=
  Function.iterate_fixed (by simp [step]) k

theorem loop_eq (f : Pack.Attempt G (real z))
    (hp : ∀ t (T : Pack G (real z) t),
      propose U S gen (point G z) (trees T) = (f t T).elim [] (fun A => trees A.pack))
    (k t : ℕ) (ht : 0 < t) (T : Pack G (real z) t) :
    ((step U S gen (point G z))^[k] (false,trees T)).2.headD [] =
      maskOf (Pack.execute f k t ht T).val := by
  induction k generalizing t with
  | zero => exact trees_first T ht
  | succ k ih =>
    rw [Function.iterate_succ_apply,Pack.execute]
    by_cases hh : t ≤ 1
    · have hs : step U S gen (point G z) (false,trees T) = (true,trees T) := by
        simp [step,hh]
      rw [hs,stopped,ite_eq_left hh]
      exact trees_first T ht
    have hs : step U S gen (point G z) (false,trees T) =
        choose (trees T) ((f t T).elim [] fun A => trees A.pack) := by
      simp [step,hh,hp]
    rw [hs,ite_eq_right hh]
    cases f t T with
    | none =>
      have hz : choose (trees T) [] = (true,trees T) := by simp [choose]
      rw [Option.elim_none,hz,stopped]
      exact trees_first T ht
    | some A =>
      rw [Option.elim_some,choose_eq]
      by_cases h : 0 < A.r ∧ t ≤ 4*A.r ∧ 2*A.r ≤ t
      · rw [ite_eq_left h]
        exact (ih A.r h.1 A.pack).trans (by simp only [dite_eq_left h])
      rw [ite_eq_right h,stopped]
      simp only [dite_eq_right h]
      exact trees_first T ht

end ThinTrees.Runtime.Face
