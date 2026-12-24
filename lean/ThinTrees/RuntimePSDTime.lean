module

public import ThinTrees.RuntimePSDData
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration

@[expose] public section

/-! # Machine time for symmetric elimination

Even for a malformed input, a step never increases the encoded length
of the pivot mask and the remaining order. All rational data used in
the step are obtained from the input and these two lists. -/

namespace ThinTrees.RuntimePSD
open ThinTrees.Runtime RuntimeDet DenseLP.Binary
open Turing.MultiTapeTM ComputableInPolyTime

variable (P : DenseLP.Machine)

section
variable {X : Type} {e : X ↪ List Bool} {A : X → Mat} {s : X → List Bool}
  {i j n : X → ℕ} {l : X → List ℕ} {v : X → List ℚ} {r : X → ℚ}

theorem unit_time (hn : ComputableInPolyTime n e encUnary)
    (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => unitVec (n x) (j x)) e encVec :=
  listTabulate (g := fun x k => if k == j x then (1 : ℚ) else 0)
    hn ((unary_beq (snd _ _) (hj.comp (fst _ _))).ite (const 1) (const 0))

theorem coeff_time (ha : ComputableInPolyTime A e encMat) (hs : ComputableInPolyTime s e encBits) :
    ComputableInPolyTime (fun x => coeff (A x) (s x)) e encMat := by
  have hi := snd e encUnary
  have h := fst e encUnary
  unfold coeff
  apply listTabulate ha.length_list'
  exact (bitsGetDWithInput (hs.comp h) hi false).ite (listGetDWithInput (ha.comp h) hi [])
    (unit_time (ha.length_list'.comp h) hi)

theorem reconstruct_time (ha : ComputableInPolyTime A e encMat) (hs : ComputableInPolyTime s e encBits)
    (hv : ComputableInPolyTime v e encVec) :
    ComputableInPolyTime (fun x => reconstruct P (A x) (s x) (v x)) e encVec := by
  have hi := snd e encUnary
  have h := fst e encUnary
  refine linear_time P (coeff_time ha hs) (b := fun x => rhs (s x) (v x)) ?_
  unfold rhs
  apply listTabulate hv.length_list'
  exact (bitsGetDWithInput (hs.comp h) hi false).ite (const 0) (listGetDWithInput (hv.comp h) hi 0)

theorem entry_time (ha : ComputableInPolyTime A e encMat) (hs : ComputableInPolyTime s e encBits)
    (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => entry P (A x) (s x) (i x) (j x)) e encRat :=
  RuntimeEllipsoid.dot_time (listGetDWithInput ha hi [])
    (reconstruct_time P ha hs (unit_time ha.length_list' hj))

theorem hits_time (ha : ComputableInPolyTime A e encMat) (hs : ComputableInPolyTime s e encBits)
    (hi : ComputableInPolyTime i e encUnary) (hl : ComputableInPolyTime l e encOrder) :
    ComputableInPolyTime (fun x => hits P (A x) (s x) (i x) (l x)) e encOrder := by
  have h := fst e encUnary
  have hq := entry_time P (ha.comp h) (hs.comp h) (hi.comp h) (snd e encUnary)
  exact filterWithInput (test := fun x j => decide (entry P (A x) (s x) (i x) j ≠ 0))
    hl (hq.decide_ne (const 0))

theorem off_time (hn : ComputableInPolyTime n e encUnary) (hi : ComputableInPolyTime i e encUnary)
    (hj : ComputableInPolyTime j e encUnary) (hr : ComputableInPolyTime r e encRat) :
    ComputableInPolyTime (fun x => off (n x) (i x) (j x) (r x)) e encVec := by
  have h := fst e encUnary
  have hk := snd e encUnary
  unfold off
  apply listTabulate hn
  exact rat_sub' ((unary_beq hk (hj.comp h)).ite (const 1) (const 0))
    (rat_mul' (hr.comp h) ((unary_beq hk (hi.comp h)).ite (const 1) (const 0)))

end

theorem step_time : ComputableInPolyTime (fun x : Mat × State => step P x.1 x.2)
    (encProd encMat encState) encState := by
  have ha := fst encMat encState
  have hq := snd encMat encState
  have hi := (headD 0 (encA := encUnary)).comp hq.snd'
  have ht := (listTail encUnary).comp hq.snd'
  have he := entry_time P ha hq.fst' hi hi
  have hstop := (listIsEmpty' encUnary).comp (hits_time P ha hq.fst' hi ht)
  have hnew := Augmentation.proposal_time.comp (hq.fst'.prod hi)
  exact ((listIsEmpty' encUnary).comp hq.snd').ite hq
    (ite_decide (rat_lt' he (const 0)) hq
      (ite_decide (rat_eq' he (const 0)) (hstop.ite (hq.fst'.prod ht) hq) (hnew.prod ht)))

theorem read_time : ComputableInPolyTime (fun x : Mat × State => read P x.1 x.2)
    (encProd encMat encState) encMat := by
  have ha := fst encMat encState
  have hq := snd encMat encState
  have hi := (headD 0 (encA := encUnary)).comp hq.snd'
  have ht := (listTail encUnary).comp hq.snd'
  have hj := (headD 0 (encA := encUnary)).comp (hits_time P ha hq.fst' hi ht)
  have hr := rat_div' (rat_add' (entry_time P ha hq.fst' hj hj) (const 1))
    (rat_mul' (const 2) (entry_time P ha hq.fst' hi hj))
  have hw := ite_decide (rat_lt' (entry_time P ha hq.fst' hi hi) (const 0))
    (unit_time ha.length_list' hi) (off_time ha.length_list' hi hj hr)
  exact ((listIsEmpty' encUnary).comp hq.snd').ite (const [])
    (cons' (reconstruct_time P ha hq.fst' hw) (const []))

lemma step_size (A : Mat) (q : State) : (encState (step P A q)).length ≤ (encState q).length := by
  rcases q with ⟨s,_|⟨i,l⟩⟩
  · simp [step]
  simp only [step,List.isEmpty_cons,Bool.false_eq_true,ite_false,List.tail_cons,List.headD_cons]
  by_cases hn : entry P A s i i < 0
  · simp [hn]
  by_cases hz : entry P A s i i = 0
  · by_cases h : hits P A s i l = [] <;>
      simp [hz,h,encState,encOrder]
  simp [hn,hz,encState,encOrder,Augmentation.proposal]

theorem run_time : ComputableInPolyTime (run P) encInput encMat := by
  have ha := fst encMat encOrder
  have hl := snd encMat encOrder
  have hi := ((bitsReplicate false).comp ha.length_list').prod hl
  have h := iterateWith_of_bounded_growth (step := step P) ha hl.length_list' hi (step_time P)
    (growth := fun _ => 0) (.const 0) (fun x q => step_size P x.1 q)
  exact (read_time P).comp (ha.prod h)

end ThinTrees.RuntimePSD
