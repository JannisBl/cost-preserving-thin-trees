module

public import ThinTrees.RuntimeEllipsoidLoop
public import ThinTrees.CheckedEllipsoid

@[expose] public section

/-! # The adaptive marginal ellipsoid on a list of past inequalities

The rows can depend on the whole history. Replaying them in chronological
order uses the same bit bound, whether or not a center is repeated. An
encoded size guard limits storage even on lists with inconsistent row lengths.
-/

namespace ThinTrees.RuntimeEllipsoid
open SmoothedSDP SmoothedSDP.Ellipsoid Turing.MultiTapeTM ComputableInPolyTime
open Marginal

def play (n b : ℕ) (s : Data) (a : Vec) : Data :=
  let t := step b s (a.map Neg.neg)
  if (encData t).length ≤ stateLength n b then t else s

def history (n b : ℕ) (rows : Mat) : Data :=
  rows.reverse.foldl (play n b) (start n b)

def nextCenter (n b : ℕ) (rows : Mat) : Vec :=
  if rows.length ≤ steps n b then (history n b rows).1 else List.replicate n 0

def ask (n b : ℕ) (rows : Mat) : Vec := nextCenter n ((n + b + 2)^8) rows

section Correctness

variable {m : ℕ}

def order (m : ℕ) : Fin (Fintype.card (Fin m)) ≃ Fin m := finCongr (Fintype.card_fin m)

theorem vector_fin (a : QVector m) : vector (order m) a = List.ofFn a := by
  apply List.ext_getElem (by simp [vector_length])
  intros
  simp only [vector, List.getElem_ofFn]
  rfl

theorem size_after {b t : ℕ} {s : State (Fin m)} (v : QVector m)
    (ht : t ≤ steps m b) (hs : Bounds b t (update b s v)) :
    (encData (pack (order m) (update b s v))).length ≤ stateLength m b := by
  have magnitude {q : ℚ} (h : |(q : ℝ)| ≤ upper b t) :
      |q| ≤ (2 : ℚ) ^ (height b + steps m b + 1) := by
    have hu : upper b t ≤ (2 : ℝ) ^ (height b + steps m b + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    exact_mod_cast h.trans hu
  have hcenter (i : Fin m) : ratBinarySize ((update b s v).z i) ≤ stateBits m b := by
    have he : 2 * upper b t ≤ (2 : ℝ) ^ (height b + steps m b + 1) := by
      rw [upper, ← pow_succ']
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hc : |(update b s v).z i| ≤ (2 : ℚ) ^ (height b + steps m b + 1) := by
      have hz := hs.center i
      unfold SmoothedSDP.Ellipsoid.embed at hz
      exact_mod_cast hz.trans he
    simp only [update, Fintype.card_fin] at hc ⊢
    exact round_size hc
  have hmat (i j : Fin m) : ratBinarySize ((update b s v).A i j) ≤ stateBits m b := by
    have hc := magnitude (q := (update b s v).A i j) (hs.entry i j)
    simp only [update, Matrix.of_apply, Fintype.card_fin] at hc ⊢
    exact round_size hc
  rw [encData, length_encProd]
  have hz := vector_bound (order m) _ hcenter
  rw [Fintype.card_fin] at hz
  refine Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hz) 1) ?_
  refine length_encList_le_mul encVec (by simp [pack, matrix]) ?_
  intro r hr
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
  simpa only [Fintype.card_fin] using vector_bound (order m) _ (hmat (order m i))

theorem history_spec (b : ℕ) (xs : List (QVector m)) (ht : xs.length ≤ steps m b) :
    history m b (xs.map List.ofFn) = pack (order m) (GLS.state b xs) := by
  induction xs with
  | nil =>
    simpa only [history, List.map_nil, List.reverse_nil, List.foldl_nil, GLS.state, Fintype.card_fin] using start_pack (order m) b
  | cons a xs ih =>
    have hh : xs.length ≤ steps m b := Nat.le_of_succ_le ht
    simp only [history, List.map_cons, List.reverse_cons, List.foldl_append,
      List.foldl_cons, List.foldl_nil] at ih ⊢
    rw [ih hh,play]
    have hneg : (List.ofFn a).map Neg.neg = vector (order m) (-a) := by
      rw [vector_fin, List.map_ofFn]
      rfl
    rw [hneg, step_pack]
    have hm : NeZero m := by
      refine ⟨fun h => ?_⟩
      simp [h, steps] at ht
    exact ite_eq_left (size_after (-a) ht (GLS.bounds (a :: xs) ht))

theorem nextCenter_spec (b : ℕ) (xs : List (QVector m)) :
    nextCenter m b (xs.map List.ofFn) = List.ofFn (GLS.center b xs) := by
  rw [nextCenter, List.length_map, GLS.center]
  split
  · rename_i hl
    rw [history_spec b xs hl]
    exact vector_fin _
  · simp only [Pi.zero_def, List.ofFn_const]

theorem ask_spec (b : ℕ) (xs : List (QVector m)) :
    ask m b (xs.map List.ofFn) = List.ofFn (checkedEllipsoid.ask b xs) :=
  nextCenter_spec _ _

end Correctness

section Time
variable {X : Type} {enc : X ↪ List Bool} {n b : X → ℕ} {xs : X → Mat}

theorem play_time (hn : ComputableInPolyTime n enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun q : (X × Data) × Vec => play (n q.1.1) (b q.1.1) q.1.2 q.2)
      (encProd (encProd enc encData) encVec) encData := by
  have hx := fst (encProd enc encData) encVec
  have hstep := step_time (hb.comp hx.fst') hx.snd' (rat_neg.map.comp (snd _ encVec))
  exact ite_decide (condition := fun q : (X × Data) × Vec =>
    (encData (step (b q.1.1) q.1.2 (q.2.map Neg.neg))).length ≤ stateLength (n q.1.1) (b q.1.1))
    (unary_le' ((encoding_length encData).comp hstep) ((stateLength_time hn hb).comp hx.fst'))
    hstep hx.snd'

theorem history_time (hn : ComputableInPolyTime n enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary)
    (hxs : ComputableInPolyTime xs enc encMat) :
    ComputableInPolyTime (fun x => history (n x) (b x) (xs x)) enc encData := by
  have hstart := start_time hn hb
  have hsize := (stateLength_time hn hb).polyBounded.add hstart.polyBounded_length
  refine foldlWith_inv (step := fun x => play (n x) (b x))
    id' ((listReverse encVec).comp hxs) hstart (play_time hn hb)
    (fun x s => (encData s).length ≤ stateLength (n x) (b x) +
      (encData (start (n x) (b x))).length)
    (fun x => Nat.le_add_left _ _) ?_ hsize (fun _ _ h => h)
  intro x s a _ hs
  simp only [play]
  split
  · exact le_trans ‹_› (Nat.le_add_right _ _)
  · exact hs

theorem nextCenter_time (hn : ComputableInPolyTime n enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary)
    (hxs : ComputableInPolyTime xs enc encMat) :
    ComputableInPolyTime (fun x => nextCenter (n x) (b x) (xs x)) enc encVec :=
  ite_decide (condition := fun x => (xs x).length ≤ steps (n x) (b x))
    (unary_le' (length_list' hxs) (steps_time hn hb))
    (history_time hn hb hxs).fst' (replicate hn (const 0))

theorem ask_time (hn : ComputableInPolyTime n enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary)
    (hxs : ComputableInPolyTime xs enc encMat) :
    ComputableInPolyTime (fun x => ask (n x) (b x) (xs x)) enc encVec :=
  nextCenter_time hn ((unary_pow 8).comp (unary_add' (unary_add' hn hb) (const 2))) hxs

end Time
end ThinTrees.RuntimeEllipsoid
