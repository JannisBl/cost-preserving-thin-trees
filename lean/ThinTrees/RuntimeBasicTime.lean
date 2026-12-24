module

public import ThinTrees.RuntimeBasicData

@[expose] public section

/-! # Polynomial time of the tight-row walk

The previous optimizer is used to compute a Boolean mask, so repeated LP
calls cannot amplify the bit length of the coefficients. The invariant
bounds every intermediate answer even on ragged or infeasible instances.
-/

namespace ThinTrees.DenseLP.Binary
open Turing.MultiTapeTM ComputableInPolyTime
abbrev encMask := encList encBool
abbrev encStep := encProd encInstance (encProd encMask encVec)

theorem negate_time : ComputableInPolyTime negate encVec encVec := rat_neg.map

theorem flags_time {X : Type} {e : X ↪ List Bool} {z : X → Instance} {u : X → List ℚ}
    (hz : ComputableInPolyTime z e encInstance) (hu : ComputableInPolyTime u e encVec) :
    ComputableInPolyTime (fun x => flags (z x) (u x)) e encMask := by
  have hp := snd e (encProd encVec encRat)
  exact mapWithInput (f := fun x p => decide (RuntimeEllipsoid.dot p.1 (u x) = p.2))
    ((zip encVec encRat).comp (hz.fst'.prod hz.snd'.fst'))
    (rat_eq' (RuntimeEllipsoid.dot_time hp.fst' (hu.comp (fst e (encProd encVec encRat)))) hp.snd')

theorem costs_time : ComputableInPolyTime (fun z : Instance => costs z.2.2.length)
    encInstance (encList encVec) := by
  have hn := length_list' (snd (encList encVec) encAnswer).snd'
  have hx := fst encInstance encUnary
  have hi := snd (encProd encInstance encUnary) encUnary
  have hj := (fst (encProd encInstance encUnary) encUnary).snd'
  unfold costs
  exact listTabulate (g := fun z j => (List.range z.2.2.length).map fun k =>
    if k = j then (-1 : ℚ) else 0) hn
    (listTabulate (g := fun p k => if k = p.2 then (-1 : ℚ) else 0) (hn.comp hx)
      (ite_decide (hi.decide_eq' hj) (const (-1)) (const 0)))

theorem augmented_time :
    ComputableInPolyTime (fun p : Instance × List Bool × List ℚ =>
      augmented p.1 p.2.1 p.2.2) encStep encInstance := by
  have hz := fst encInstance (encProd encMask encVec)
  have h := snd encInstance (encProd encMask encVec)
  have hA := ((snd encVec encBool).ite (negate_time.comp (fst encVec encBool))
    (fst encVec encBool)).map.comp ((zip encVec encBool).comp (hz.fst'.prod h.fst'))
  have hb := ((snd encRat encBool).ite (rat_neg.comp (fst encRat encBool))
    (fst encRat encBool)).map.comp ((zip encRat encBool).comp (hz.snd'.fst'.prod h.fst'))
  exact ((listAppend encVec).comp (hz.fst'.prod hA)).prod
    (((listAppend encRat).comp (hz.snd'.fst'.prod hb)).prod h.snd')

variable (P : Machine)

theorem first_time : ComputableInPolyTime (first P) encInstance encVec := by
  have hz := snd (encList encVec) encAnswer
  exact (solve_time P).fst'.comp ((fst _ _).prod (hz.fst'.prod (negate_time.comp hz.snd')))

theorem probe_time :
    ComputableInPolyTime (fun p : Instance × List Bool × List ℚ =>
      (solve P (augmented p.1 p.2.1 p.2.2)).1) encStep encVec :=
  (solve_time P).fst'.comp augmented_time

theorem refine_time :
    ComputableInPolyTime (fun p : (Instance × List ℚ) × List ℚ =>
      refinePoint P p.1.1 p.1.2 p.2) (encProd (encProd encInstance encVec) encVec) encVec := by
  have hx := fst (encProd encInstance encVec) encVec
  have hh := (flags_time hx.fst' hx.snd').prod (snd (encProd encInstance encVec) encVec)
  have h := (probe_time P).comp (hx.fst'.prod hh)
  simpa only [Function.comp_def, refinePoint] using h

def probeLimit (z : Instance) :=
  2 * (encInstance z).length + 1 + (2 * (z.2.1.length * 3) + 1 +
    (encList encVec (costs z.2.2.length)).length)

theorem limit_poly : PolyBounded (fun z => (encInstance z).length) probeLimit := by
  have h := (length_list' (snd (encList encVec) encAnswer).fst').polyBounded
  exact ((PolyBounded.const 2 |>.mul .self).add (.const 1)).add
    ((((PolyBounded.const 2).mul (h.mul (.const 3))).add (.const 1)).add
      costs_time.polyBounded_length)

theorem probe_bound (z : Instance) (u c : List ℚ) (hc : c ∈ costs z.2.2.length) :
    (encStep (z,flags z u,c)).length ≤ probeLimit z := by
  have hv := SizedListEncoding.length_elem_le (encL := encList encVec)
    (encA := encVec) _ _ hc
  have hf : (encMask (flags z u)).length ≤ z.2.1.length * 3 := by
    rw [length_encList_of_forall encBool _ (k := 1) (fun _ _ => rfl)]
    simp [flags]
  rw [probeLimit, length_encProd, length_encProd encMask encVec]
  exact Nat.add_le_add_left (Nat.add_le_add
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hf) 1) hv) _

theorem basic_time : ComputableInPolyTime (basic P) encInstance encVec := by
  obtain ⟨a,b,hb⟩ := (probe_time P).polyBounded_length.exists_le
  let bound := fun z => (encVec (first P z)).length + a * (probeLimit z + 1)^b
  have h : PolyBounded (fun z => (encInstance z).length) bound :=
    (first_time P).polyBounded_length.add
      ((PolyBounded.const a).mul ((limit_poly.add (.const 1)).pow b))
  refine foldlWith_inv (step := refinePoint P) id' costs_time (first_time P)
    (refine_time P) (fun z u => (encVec u).length ≤ bound z)
    (fun _ => Nat.le_add_right _ _) ?_ h (fun _ _ hu => hu)
  intro z u c hc _
  exact (hb (z,flags z u,c)).trans ((Nat.mul_le_mul_left a
    (Nat.pow_le_pow_left (Nat.add_le_add_right (probe_bound z u c hc) 1) b)).trans
    (Nat.le_add_left _ _))

end ThinTrees.DenseLP.Binary
