module

public import ThinTrees.RuntimeEllipsoidLoop
public import ThinTrees.TerminalOptimize
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

@[expose] public section

/-! # Threshold and terminal controllers on binary rationals

An oracle returns an acceptance bit and an outward normal when rejected.
On acceptance, the threshold search uses zero and minimization uses the
objective. The reverse scan preserves the tie-breaking rule in `best`. -/

namespace ThinTrees.RuntimeEllipsoid
open SmoothedSDP.Ellipsoid Turing.MultiTapeTM ComputableInPolyTime
open Midpoint.SDP.Ellipsoid

abbrev Answer := Bool × Vec
abbrev encAnswer := encProd encBool encVec

def answer (a : Answer) (p : Vec) : Vec := if a.1 then p else a.2

def test (n b : ℕ) (f : Vec → Answer) : Bool :=
  let xs := centers n b (fun v => answer (f v) (List.replicate n 0))
  xs.any fun v => (f v).1

def choose (f : Vec → Answer) (p y x : Vec) : Vec :=
  if (f x).1 && decide (dot p x < dot p y) then x else y

def scan (f : Vec → Answer) (p y : Vec) (xs : List Vec) : Vec :=
  xs.reverse.foldl (choose f p) y

def optimize (n b : ℕ) (f : Vec → Answer) (p y : Vec) : Vec :=
  scan f p y (centers n b (fun v => answer (f v) p))

section Representation
variable {K : Type} [Fintype K] (e : Fin (Fintype.card K) ≃ K)

/-- The empty vector on acceptance is never interpreted as a cut. -/
def report (a : Option (K → ℚ)) : Answer :=
  (a.isNone, (a.map (vector e)).getD [])

variable {f : Vec → Answer} {o : Threshold.Oracle K}
    (agree : ∀ x, f (vector e x) = report e (o x))

include agree

theorem answer_spec (x p : K → ℚ) :
    answer (f (vector e x)) (vector e p) = vector e ((o x).getD p) := by
  rw [agree]
  cases o x <;> rfl

theorem scan_spec (p y : K → ℚ) (xs : List (K → ℚ)) :
    scan f (vector e p) (vector e y) (xs.map (vector e)) = vector e (best o p y xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [scan, List.map_cons, List.reverse_cons, List.foldl_append, List.foldl_cons,
      List.foldl_nil] at ih ⊢
    rw [ih, best, choose, agree, dot_vector, dot_vector]
    simp only [report]
    rw [apply_ite (vector e)]
    rfl

variable [DecidableEq K]

theorem test_spec (b : ℕ) : test (Fintype.card K) b f = Threshold.test o b := by
  have h (x : K → ℚ) : answer (f (vector e x)) (List.replicate (Fintype.card K) 0) =
      vector e (Threshold.gradient o x) := by
    simpa only [Threshold.gradient, vector, Pi.zero_apply, List.ofFn_const] using answer_spec e agree x 0
  rw [test, valid_centers e (g := Threshold.gradient o) h]
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true, Threshold.test, decide_eq_true_eq]
  constructor
  · rintro ⟨x,hx,ha⟩
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    exact ⟨i, by simpa only [agree, report, Option.isNone_iff_eq_none] using ha⟩
  · rintro ⟨i,hi⟩
    exact ⟨_,List.mem_map.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩, by rw [agree,hi]; rfl⟩

theorem optimize_spec (b : ℕ) (p y : K → ℚ) :
    optimize (Fintype.card K) b f (vector e p) (vector e y) = vector e (minimize o p b y) := by
  rw [optimize, valid_centers e (g := direction o p) (fun v => answer_spec e agree v p)]
  exact scan_spec e agree _ _ _

end Representation

section Time
variable {X : Type} {enc : X ↪ List Bool} {n b : X → ℕ} {f : X → Vec → Answer}
    {p y : X → Vec} {xs : X → List Vec}

theorem answer_time (hp : ComputableInPolyTime p enc encVec)
    (hf : ComputableInPolyTime (fun q : X × Vec => f q.1 q.2) (encProd enc encVec) encAnswer) :
    ComputableInPolyTime (fun q : X × Vec => answer (f q.1 q.2) (p q.1))
      (encProd enc encVec) encVec :=
  hf.fst'.ite (hp.comp (fst _ _)) hf.snd'

theorem test_time (hn : ComputableInPolyTime n enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary)
    (hf : ComputableInPolyTime (fun q : X × Vec => f q.1 q.2) (encProd enc encVec) encAnswer) :
    ComputableInPolyTime (fun x => test (n x) (b x) (f x)) enc encBool :=
  anyWithInput (test := fun x v => (f x v).1) (centers_time
    (f := fun x v => answer (f x v) (List.replicate (n x) 0)) hn hb
    (answer_time (replicate hn (const 0)) hf)) hf.fst'

theorem choose_time (hp : ComputableInPolyTime p enc encVec)
    (hf : ComputableInPolyTime (fun q : X × Vec => f q.1 q.2) (encProd enc encVec) encAnswer) :
    ComputableInPolyTime (fun q : (X × Vec) × Vec => choose (f q.1.1) (p q.1.1) q.1.2 q.2)
      (encProd (encProd enc encVec) encVec) encVec := by
  have hy := fst (encProd enc encVec) encVec
  have hx := snd (encProd enc encVec) encVec
  have hq := hp.comp hy.fst'
  exact (bool_and' (hf.fst'.comp (hy.fst'.prod hx))
    (rat_lt' (dot_time hq hx) (dot_time hq hy.snd'))).ite hx hy.snd'

theorem scan_time (hp : ComputableInPolyTime p enc encVec)
    (hy : ComputableInPolyTime y enc encVec) (hxs : ComputableInPolyTime xs enc encMat)
    (hf : ComputableInPolyTime (fun q : X × Vec => f q.1 q.2) (encProd enc encVec) encAnswer) :
    ComputableInPolyTime (fun x => scan (f x) (p x) (y x) (xs x)) enc encVec := by
  have hr := (listReverse encVec).comp hxs
  refine foldlWith_inv (step := fun x => choose (f x) (p x))
    id' hr hy (choose_time hp hf) (fun x z => z = y x ∨ z ∈ (xs x).reverse)
    (fun x => .inl rfl) ?_ (hy.polyBounded_length.add hr.polyBounded_length) ?_
  · intro x z v hv hz
    unfold choose
    split
    · exact .inr hv
    · exact hz
  · intro x z hz
    rcases hz with rfl | h
    · exact Nat.le_add_right _ _
    · have hlen := List.le_sum_of_mem
        ((List.mem_map (f := fun a => (encVec a).length)).mpr ⟨z,h,rfl⟩)
      exact (hlen.trans (sum_length_le_length_encList encVec _)).trans (Nat.le_add_left _ _)

theorem optimize_time (hn : ComputableInPolyTime n enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary) (hp : ComputableInPolyTime p enc encVec)
    (hy : ComputableInPolyTime y enc encVec)
    (hf : ComputableInPolyTime (fun q : X × Vec => f q.1 q.2) (encProd enc encVec) encAnswer) :
    ComputableInPolyTime (fun x => optimize (n x) (b x) (f x) (p x) (y x)) enc encVec :=
  scan_time hp hy (centers_time (f := fun x v => answer (f x v) (p x))
    hn hb (answer_time hp hf)) hf

end Time

end ThinTrees.RuntimeEllipsoid
