module

public import ThinTrees.RuntimeEllipsoidStep
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration

@[expose] public section

/-! # Uniform polynomial time for all ellipsoid queries

We use the rounded-state theorem on every reachable prefix. The encoding
bound includes all delimiters for the center, matrix, and individual rows.
The time proof uses one polytime machine for the normal, with the original
input and the current rational center as its arguments. -/

namespace ThinTrees.RuntimeEllipsoid
open SmoothedSDP SmoothedSDP.Ellipsoid Turing.MultiTapeTM ComputableInPolyTime

def stateLength (n b : ℕ) :=
  let rowBits := n * (2 * stateBits n b + 1)
  2 * rowBits + 1 + n * (2 * rowBits + 1)

section Bounds
variable {K : Type} [Fintype K] (e : Fin (Fintype.card K) ≃ K)

theorem vector_bound (v : K → ℚ) {b : ℕ} (h : ∀ i, ratBinarySize (v i) ≤ b) :
    (encVec (vector e v)).length ≤ Fintype.card K * (2 * b + 1) := by
  refine length_encList_le_mul encRat (vector_length e v).le ?_
  intro q hq
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
  refine le_trans ?_ (h (e i))
  rw [length_encRat, ratBinarySize]
  omega

theorem pack_bound [DecidableEq K] (b t : ℕ) (g : (K → ℚ) → K → ℚ)
    (ht : t ≤ steps (Fintype.card K) b) :
    (encData (pack e (run b g t))).length ≤ stateLength (Fintype.card K) b := by
  have h : (∀ i, ratBinarySize ((run b g t).z i) ≤ stateBits (Fintype.card K) b) ∧
      (∀ i j, ratBinarySize ((run b g t).A i j) ≤ stateBits (Fintype.card K) b) := by
    cases isEmpty_or_nonempty K with
    | inl hK => exact ⟨fun i => isEmptyElim i,fun i => isEmptyElim i⟩
    | inr hK => exact state_size ht (run_bounds g ht)
  rw [encData, length_encProd]
  refine Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2
    (vector_bound e _ h.1)) 1) ?_
  refine length_encList_le_mul encVec List.length_ofFn.le ?_
  intro r hr
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
  exact vector_bound e _ (h.2 (e i))

theorem iterate_bound (n b t : ℕ) (oracle : Vec → Vec) (ht : t ≤ steps n b) :
    (encData ((advance b oracle)^[t] (start n b))).length ≤ stateLength n b := by
  let e := (Fintype.equivFin (Fin n)).symm
  obtain ⟨g,hg⟩ := fits e oracle
  have h := pack_bound e b t g (by simpa using ht)
  rw [← iterate_pack e hg] at h
  simpa only [Fintype.card_fin] using h

end Bounds

section Loop
variable {X : Type} {enc : X ↪ List Bool} {n b t : X → ℕ} {f : X → Vec → Vec}

theorem stateLength_time (hn : ComputableInPolyTime n enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun i => stateLength (n i) (b i)) enc encUnary := by
  have hs := steps_time hn hb
  have hbits := unary_mul' (const 16) (unary_add' (unary_add' (precision_time hn hb)
    (unary_add' (unary_add' (height_time hb) hs) (const 1))) (const 1))
  have hr := unary_mul' hn (unary_add' (unary_mul' (const 2) hbits) (const 1))
  have hc := unary_add' (unary_mul' (const 2) hr) (const 1)
  exact unary_add' hc (unary_mul' hn hc)

theorem prefix_time (hn : ComputableInPolyTime n enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary) (ht : ComputableInPolyTime t enc encUnary)
    (hf : ComputableInPolyTime (fun p : X × Vec => f p.1 p.2) (encProd enc encVec) encVec) :
    ComputableInPolyTime (fun x => prefixState (n x) (b x) (f x) (t x)) enc encData := by
  have hs := snd enc encData
  have hx := fst enc encData
  have hv := fit_time (length_list' hs.fst') (hf.comp (hx.prod hs.fst'))
  have hcount := unary_min.comp (ht.prod (steps_time hn hb))
  refine iterateWith (step := fun x => advance (b x) (f x)) id' hcount (start_time hn hb)
    (step_time (hb.comp hx) hs hv) (stateLength_time hn hb).polyBounded ?_
  intro x i hi
  exact iterate_bound _ _ _ _ (hi.trans (min_le_right _ _))

theorem centers_time (hn : ComputableInPolyTime n enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary)
    (hf : ComputableInPolyTime (fun p : X × Vec => f p.1 p.2) (encProd enc encVec) encVec) :
    ComputableInPolyTime (fun x => centers (n x) (b x) (f x)) enc encMat := by
  have hx := fst enc encUnary
  have hy := fst (encProd enc encUnary) encVec
  refine listTabulate (g := fun x t => (prefixState (n x) (b x) (f x) t).1)
    (unary_add' (steps_time hn hb) (const 1)) ?_
  exact (prefix_time (f := fun p : X × ℕ => f p.1) (hn.comp hx) (hb.comp hx) (snd _ _)
    (hf.comp (hy.fst'.prod (snd _ _)))).fst'

end Loop

end ThinTrees.RuntimeEllipsoid
