module

public import ThinTrees.RuntimeEllipsoidData
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat.Sum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary

@[expose] public section

/-! # Polynomial bit complexity of the rounded ellipsoid step

The matrix and center entries use the binary rational encoding of
CSLib Frontier, including normalization of each rational result.
Dimension, precision and the logarithms of the radii use unary.
-/

namespace ThinTrees.RuntimeEllipsoid
open SmoothedSDP.Ellipsoid Turing.MultiTapeTM ComputableInPolyTime

abbrev encVec := encList encRat
abbrev encMat := encList encVec
abbrev encData := encProd encVec encMat

section Arithmetic
variable {X : Type} {enc : X ↪ List Bool} {n b : X → ℕ} {x : X → ℚ}

theorem height_time (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun i => height (b i)) enc encUnary :=
  unary_mul' (const 2) (unary_add' hb (const 1))

theorem steps_time (hn : ComputableInPolyTime n enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun i => steps (n i) (b i)) enc encUnary :=
  unary_mul' (unary_mul' (const 32768) hn)
    (unary_add' (unary_mul' (unary_add' (height_time hb) (unary_mul' (const 2) hb)) hn) (const 1))

theorem precision_time (hn : ComputableInPolyTime n enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun i => precision (n i) (b i)) enc encUnary :=
  unary_add' (unary_add' (steps_time hn hb) (const 23)) (unary_mul' (const 3) hn)

theorem eta_time (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun i => eta (n i)) enc encRat :=
  rat_div' (const 1) (rat_mul' (const 1024) (rat_natCast.comp (unary_to_binary.comp hn)))

theorem scale_time : ComputableInPolyTime scale encRat encRat :=
  rat_div' (rat_pow' (const 2) ((unary_div_const 2).comp (binary_size.comp rat_den)))
    (rat_mul' (const 2) (rat_pow' (const 2)
      ((unary_div_const 2).comp (binary_size.comp (intBin_natAbs.comp rat_num)))))

theorem trunc_time : ComputableInPolyTime trunc encRat encIntBin := by
  have q := intBin_natCast.comp (binary_div' (intBin_natAbs.comp rat_num) rat_den)
  exact ite_decide (condition := fun x : ℚ => x.num < 0)
    (intBin_isNeg.comp rat_num) (intBin_neg.comp q) q

theorem round_time (hn : ComputableInPolyTime n enc encUnary)
    (hx : ComputableInPolyTime x enc encRat) :
    ComputableInPolyTime (fun i => SmoothedSDP.Ellipsoid.round (n i) (x i)) enc encRat := by
  have power := rat_pow' (const 2) hn
  exact rat_div' (rat_intCast.comp (trunc_time.comp (rat_mul' hx power))) power

end Arithmetic

section Vectors
variable {X : Type} {enc : X ↪ List Bool} {p : X → ℕ} {a t : X → ℚ}
    {u v : X → Vec} {A : X → Mat} {s : X → Data}

theorem dot_time (hu : ComputableInPolyTime u enc encVec)
    (hv : ComputableInPolyTime v enc encVec) :
    ComputableInPolyTime (fun i => dot (u i) (v i)) enc encRat :=
  rat_sum.comp (rat_mul.map.comp ((zip encRat encRat).comp (hu.prod hv)))

theorem mul_time (ha : ComputableInPolyTime A enc encMat)
    (hv : ComputableInPolyTime v enc encVec) :
    ComputableInPolyTime (fun i => mul (A i) (v i)) enc encVec :=
  mapWithInput (f := fun i r => dot r (v i)) ha (dot_time (snd _ _) (hv.comp (fst _ _)))

theorem normal_time (ha : ComputableInPolyTime A enc encMat)
    (hv : ComputableInPolyTime v enc encVec) :
    ComputableInPolyTime (fun i => normal (A i) (v i)) enc encVec := by
  have hs := scale_time.comp (dot_time hv (mul_time ha hv))
  exact mapWithInput (f := fun i x => scale (dot (v i) (mul (A i) (v i))) * x) hv
    (rat_mul' (hs.comp (fst _ _)) (snd _ _))

theorem move_time (hp : ComputableInPolyTime p enc encUnary)
    (ha : ComputableInPolyTime a enc encRat) (hu : ComputableInPolyTime u enc encVec)
    (hv : ComputableInPolyTime v enc encVec) :
    ComputableInPolyTime (fun i => move (p i) (a i) (u i) (v i)) enc encVec := by
  have hx := snd enc (encProd encRat encRat)
  exact mapWithInput (f := fun (i : X) (x : ℚ × ℚ) =>
    SmoothedSDP.Ellipsoid.round (p i) (x.1 - a i * x.2))
    ((zip encRat encRat).comp (hu.prod hv))
    (round_time (hp.comp (fst _ _)) (rat_sub' hx.fst' (rat_mul' (ha.comp (fst _ _)) hx.snd')))

theorem row_time (hp : ComputableInPolyTime p enc encUnary)
    (ha : ComputableInPolyTime a enc encRat) (ht : ComputableInPolyTime t enc encRat)
    (hu : ComputableInPolyTime u enc encVec) (hv : ComputableInPolyTime v enc encVec) :
    ComputableInPolyTime (fun i => row (p i) (a i) (t i) (u i) (v i)) enc encVec := by
  have hx := snd enc (encProd encRat encRat)
  have hc := rat_add' (const 1) (rat_mul' (const 5) (rat_pow' ha (const 2)))
  exact mapWithInput (f := fun (i : X) (x : ℚ × ℚ) => SmoothedSDP.Ellipsoid.round (p i)
      ((1 + 5 * (a i)^2) * x.1 - a i * t i * x.2))
    ((zip encRat encRat).comp (hu.prod hv))
    (round_time (hp.comp (fst _ _)) (rat_sub' (rat_mul' (hc.comp (fst _ _)) hx.fst')
      (rat_mul' ((rat_mul' ha ht).comp (fst _ _)) hx.snd')))

theorem shape_time (hp : ComputableInPolyTime p enc encUnary)
    (ha : ComputableInPolyTime a enc encRat) (hA : ComputableInPolyTime A enc encMat)
    (hv : ComputableInPolyTime v enc encVec) :
    ComputableInPolyTime (fun i => shape (p i) (a i) (A i) (v i)) enc encMat := by
  have hx := snd enc (encProd encVec encRat)
  exact mapWithInput (f := fun (i : X) (x : Vec × ℚ) => row (p i) (a i) x.2 x.1 (v i))
    ((zip encVec encRat).comp (hA.prod hv))
    (row_time (hp.comp (fst _ _)) (ha.comp (fst _ _)) hx.snd' hx.fst' (hv.comp (fst _ _)))

theorem step_time (hb : ComputableInPolyTime p enc encUnary)
    (hs : ComputableInPolyTime s enc encData) (hv : ComputableInPolyTime v enc encVec) :
    ComputableInPolyTime (fun i => step (p i) (s i) (v i)) enc encData := by
  have hn := length_list' hs.fst'
  have hp := precision_time hn hb
  have ha := eta_time hn
  have hu := mul_time hs.snd' (normal_time hs.snd' hv)
  exact (move_time hp ha hs.fst' hu).prod (shape_time hp ha hs.snd' hu)

theorem fit_time (hn : ComputableInPolyTime p enc encUnary)
    (hv : ComputableInPolyTime v enc encVec) :
    ComputableInPolyTime (fun i => fit (p i) (v i)) enc encVec :=
  (unary_beq (length_list' hv) hn).ite hv (replicate hn (const 0))

theorem start_time {n : X → ℕ} (hn : ComputableInPolyTime n enc encUnary)
    (hb : ComputableInPolyTime p enc encUnary) :
    ComputableInPolyTime (fun i => start (n i) (p i)) enc encData := by
  have hs := rat_pow' (const 2) (height_time hb)
  have hfst := fst enc encUnary
  have hright := snd (encProd enc encUnary) encUnary
  have hleft := fst (encProd enc encUnary) encUnary
  have hentry := rat_mul' (hs.comp hleft.fst')
    ((unary_beq hleft.snd' hright).ite (const 1) (const 0))
  exact (replicate hn (const 0)).prod (listTabulate
    (g := fun x i => (List.range (n x)).map fun j =>
      (2 : ℚ)^height (p x) * if i == j then 1 else 0)
    hn (listTabulate (g := fun (x : X × ℕ) (j : ℕ) =>
      (2 : ℚ)^height (p x.1) * if x.2 == j then 1 else 0) (hn.comp hfst) hentry))

end Vectors

end ThinTrees.RuntimeEllipsoid
