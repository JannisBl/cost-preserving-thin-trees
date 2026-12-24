module

public import ThinTrees.RuntimeSigning
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration

@[expose] public section

/-! # Turing machine for the signed square roots in a joint query

The inputs are a packing parameter and the signed rational factors and
radicands of all coordinates. The machine computes the required precision
from the dimensions, bisects, and returns exactly the same rationals as
`Discrepancy.query`. The loop has a bit bound even on inputs that fail
the mathematical hypotheses for the approximation guarantee.
-/

namespace ThinTrees.Discrepancy.SigningData
open Turing.MultiTapeTM ThinTrees.Frame

/-- A rational represented by a possibly unreduced signed fraction also
has a short reduced binary encoding. -/
theorem sized_length {q : ℚ} {k : ℕ} (h : Sized k q) :
    (encRat q).length ≤ 3*k + 7 := by
  obtain ⟨p, r, _, hp, hr, rfl⟩ := h
  rw [← Rat.divInt_eq_div]
  refine (length_encRat_divInt_le p r).trans ?_
  rw [length_encIntBin, length_encIntBin]
  have hk : (2:ℕ)^k < 2^(k+1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  have := Nat.size_le.mpr (hp.trans_lt hk)
  have := Nat.size_le.mpr (hr.trans_lt hk)
  omega

abbrev encPair : ℚ × ℚ ↪ List Bool := encProd encRat encRat

def bisect (q : ℚ) (p : ℚ × ℚ) : ℚ × ℚ :=
  let c := (p.1+p.2)/2
  if c^2 ≤ q then (c,p.2) else (p.1,c)

theorem bisect_eq (q : ℚ) (i : ℕ) : (bisect q)^[i] (0,2) = bracket q i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih, bracket]; rfl

open ComputableInPolyTime in
theorem bisectTime :
    ComputableInPolyTime (fun x : ℚ × ℚ × ℚ => bisect x.1 x.2)
      (encProd encRat encPair) encPair := by
  have hq := fst encRat encPair
  have hp := snd encRat encPair
  have hc := rat_div' (rat_add' hp.fst' hp.snd') (const 2)
  unfold bisect
  simp only [sq]
  exact ite_decide (rat_le' (rat_mul' hc hc) hq) (hc.prod hp.snd') (hp.fst'.prod hc)

open ComputableInPolyTime in
theorem bracketTime :
    ComputableInPolyTime (fun x : ℚ × ℕ => bracket x.1 x.2)
      (encProd encRat encUnary) encPair := by
  have hs : PolyBounded (fun x : ℚ × ℕ => (encProd encRat encUnary x).length)
      (fun x => 9*x.2 + 31) :=
    polyBounded (unary_add' (unary_mul' (const 9) (snd encRat encUnary)) (const 31))
  have h := iterateWith (step := bisect) (init := fun _ => (0,2))
    (fst encRat encUnary) (snd encRat encUnary) (const _) bisectTime hs
    (by
      intro x i hi
      rw [bisect_eq]
      obtain ⟨lo,hi'⟩ := bracket_bits x.1 i
      have := sized_length lo.size
      have := sized_length hi'.size
      rw [encPair, length_encProd]
      omega)
  simpa only [bisect_eq] using h

open ComputableInPolyTime in
theorem coordinateTime :
    ComputableInPolyTime (fun x : ℕ × ℚ × ℚ => coordinate x.2.1 x.2.2 x.1)
      (encProd encUnary encPair) encRat := by
  have hi := fst encUnary encPair
  have hp := snd encUnary encPair
  have hq := rat_mul' (rat_mul' hp.fst' hp.fst') hp.snd'
  have hy := (bracketTime.comp (hq.prod (unary_add' hi (const 1)))).fst'
  unfold coordinate
  simp only [sq]
  exact ite_decide (rat_lt' hp.fst' (const 0)) (rat_neg' hy) hy

abbrev Row := List (ℚ × ℚ)
abbrev Raw := ℕ × List Row
abbrev encRow : Row ↪ List Bool := encList encPair
abbrev encRaw : Raw ↪ List Bool := encProd encUnary (encList encRow)

/-- The row length is the dimension. This convention works on empty
families and rows and defines a total computation on ragged lists too. -/
def approximate (x : Raw) : Vectors :=
  x.2.map fun row => row.map fun p => coordinate p.1 p.2 (digits x.1 x.2.length row.length)

open ComputableInPolyTime in
theorem approximateTime : ComputableInPolyTime approximate encRaw encVectors := by
  let enc := encProd encUnary encUnary
  have hn := fst enc encRow
  have hr := snd enc encRow
  have hb := (unary_pow 2).comp hn.fst'
  have hcount := unary_mul' (unary_mul' (unary_mul' (const 100) hb)
    (unary_add' (const 1) hn.snd')) (unary_add' (const 1) (length_list' hr))
  have hd := (unary_clog_const 2).comp hcount
  have hrow := mapWith coordinateTime hd hr
  have hrows := snd encUnary (encList encRow)
  have h := mapWith hrow ((fst encUnary (encList encRow)).prod (length_list' hrows)) hrows
  unfold approximate digits
  simpa only [Function.comp_def] using h

variable {E D : Type} [Fintype E] [Fintype D]

def raw (order : Numbering) (X : E → D → Expr) (b : ℕ) : Raw :=
  (b, List.ofFn fun e => List.ofFn fun i =>
    let c := X ((order E).symm e) ((order D).symm i)
    (c.a,c.r))

theorem approximate_eq (order : Numbering) (X : E → D → Expr) (b : ℕ) :
    approximate (raw order X b) = vectors (order E) (order D) (query X b) := by
  simp only [approximate, raw, List.map_ofFn, Function.comp_def, List.length_ofFn]
  rfl

end ThinTrees.Discrepancy.SigningData
