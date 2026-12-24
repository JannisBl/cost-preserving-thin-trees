module

public import ThinTrees.RuntimeEntropyInput
public import ThinTrees.RuntimeEllipsoidController
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

@[expose] public section

/-! # Binary entropy branch of the threshold oracle

Given the coordinate positions of the bins, construct the answer in
the threshold controller's representation. On a violated constraint,
compute each coordinate of the outward normal by evaluating its affine
functional at zero and the corresponding unit vector. -/

namespace ThinTrees.RuntimeEntropy
open RuntimeDet RuntimeSFM
open DenseLP.Binary (encVec)
open Turing.MultiTapeTM ComputableInPolyTime
open Midpoint.Program Threshold
open RuntimeEllipsoid (vector Answer encAnswer)

def outward (n : ℕ) (f : List ℚ → ℚ) : List ℚ :=
  (List.range n).map fun i => f (List.replicate n 0) - f (unitVec n i)

theorem outward_time {X : Type} {enc : X ↪ List Bool} {n : X → ℕ} {f : X → List ℚ → ℚ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hf : ComputableInPolyTime (fun p : X × List ℚ => f p.1 p.2)
      (encProd enc encVec) encRat) :
    ComputableInPolyTime (fun i => outward (n i) (f i)) enc encVec := by
  have hp := fst enc encUnary
  have hq := snd enc encUnary
  have hu := listTabulate (encB := encRat) (g := fun i k => if k == i.2 then (1 : ℚ) else 0)
    (hn.comp hp) ((unary_beq (snd _ _) (hq.comp (fst _ _))).ite (const 1) (const 0))
  have hz := hf.comp (hp.prod (replicate (hn.comp hp) (const 0)))
  unfold outward
  apply listTabulate hn
  exact rat_sub' hz (hf.comp (hp.prod hu))

theorem outward_eq {K : Type} [Fintype K] [DecidableEq K] (e : Fin (Fintype.card K) ≃ K)
    {f : List ℚ → ℚ} {g : (K → ℚ) → ℚ} (h : ∀ y, f (vector e y) = g y) :
    outward (Fintype.card K) f = vector e (Chart.outward g) := by
  have hz : List.replicate (Fintype.card K) (0 : ℚ) = vector e 0 := by
    simp only [vector,Pi.zero_apply,List.ofFn_const]
  have hu (i : Fin (Fintype.card K)) :
      unitVec (Fintype.card K) i.val = vector e (Pi.single (e i) 1) := by
    rw [unitVec,Runtime.tabulate_eq,vector]
    refine congrArg List.ofFn (funext fun j => ?_)
    simp only [beq_iff_eq,Fin.val_inj,Pi.single_apply,e.apply_eq_iff_eq]
  simp only [outward,Runtime.tabulate_eq,hz,hu,h]
  rfl

variable (P : DenseLP.Machine)

def cut (u : Word) (ω : ℚ) (fs : List Fields) (x : List ℚ) : Answer :=
  let r := (scan P u ω (inputs u x fs)).2
  (r.isNone,r.elim [] (fun p => outward x.length (evaluate P u x p)))

theorem cut_time {X : Type} {enc : X ↪ List Bool} {u : X → Word} {ω : X → ℚ}
    {fs : X → List Fields} {x : X → List ℚ}
    (hu : ComputableInPolyTime u enc encBits) (hω : ComputableInPolyTime ω enc encRat)
    (hf : ComputableInPolyTime fs enc (encList encFields))
    (hx : ComputableInPolyTime x enc encVec) :
    ComputableInPolyTime (fun i => cut P (u i) (ω i) (fs i) (x i)) enc encAnswer := by
  have hr := (scan_time P hu hω (inputs_time hu hx hf)).snd'
  let e := encProd encFields encBits
  have hp := fst enc e
  have hq := snd enc e
  have hc := fst (encProd enc e) encVec
  have he := evaluate_time P ((hu.comp hp).comp hc) ((hx.comp hp).comp hc) (hq.comp hc)
    (snd (encProd enc e) encVec)
  have hb := outward_time (X := X × Fields × Word)
    (f := fun i => evaluate P (u i.1) (x i.1) i.2) (length_list' (hx.comp hp)) he
  have hg := optionElimWithInput (encC := encVec)
    (body := fun i p => outward (x i).length (evaluate P (u i) (x i) p)) hr (const []) hb
  exact (optionIsNone hr).prod hg

theorem cut_eq {E G D : Type} [Fintype E] [DecidableEq E] [Fintype G] [Fintype D]
    [DecidableEq (Chart.K E G D)]
    (e : Fin (Fintype.card (Chart.K E G D)) ≃ Chart.K E G D)
    (R : Midpoint.Program (E × Bool) E G D) {σ : E → ℝ} (hd : R.Data σ)
    (U : Finset E) {ω : ℚ} (hω : 0 < ω) (x : Chart.K E G D → ℚ)
    (hx : R.Explicit σ U (Chart.decode R σ U (Chart.cast x))) :
    cut P (code U) ω (Finset.univ.toList.map (fields e)) (vector e x) =
      RuntimeEllipsoid.report e ((entropy R σ U ω x).map Chart.outward) := by
  rw [cut,inputs_eq,threshold_scan_eq P (fields e) U R σ hω x hx,entropy]
  cases Entropy.scan U ω x with
  | none => rfl
  | some p =>
    have he := outward_eq e (evaluate_eq e P R hd U x hx p)
    rw [RuntimeEllipsoid.vector_length]
    exact Prod.ext rfl he

end ThinTrees.RuntimeEntropy
