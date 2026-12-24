module

public import ThinTrees.RuntimeBridge

@[expose] public section

/-! # Dyadic prize levels

At level j+1 the increment machine is called with j and the current
binary numerators. Each numerator is halved by integer division and
then receives at most one unit. The number of entries stays fixed.
Even on arbitrary masks, each entry grows by at most one bit per step.
-/

namespace ThinTrees.Runtime.PrizeLevels
open Turing.MultiTapeTM ComputableInPolyTime
open Marginal PrizeAlgorithm RuntimeMarginal CostLP.IntegerCut.EK

abbrev Input := SignedInput × List Bool × ℕ
abbrev encInput := encProd encSignedInput (encProd encBits encUnary)
abbrev Level := ℕ × List ℕ
abbrev encLevel := encProd encUnary (encList encNat)
abbrev Call := Input × ℕ × List ℕ
abbrev encCall := encProd encInput encLevel
abbrev Increment := Call → List Bool

def advance (l : List ℕ) (s : List Bool) :=
  (List.range l.length).map fun i => l.getD i 0 / 2 + if s.getD i false then 1 else 0

def step (inc : Increment) (x : Input) (a : Level) : Level :=
  let j := a.1 - 1
  (j,advance a.2 (inc (x,j,a.2)))

def finish (l : List ℕ) := l.map fun v => decide (v = 1)

def levels (inc : Increment) (x : Call) :=
  finish (((step inc x.1)^[x.2.1] x.2).2)

theorem advance_time : ComputableInPolyTime (fun p : List ℕ × List Bool => advance p.1 p.2)
    (encProd (encList encNat) encBits) (encList encNat) := by
  have hp := fst (encProd (encList encNat) encBits) encUnary
  have hi := snd (encProd (encList encNat) encBits) encUnary
  have hx := listGetDWithInput hp.fst' hi 0
  have hb := bitsGetDWithInput hp.snd' hi false
  unfold advance
  apply listTabulate (fst (encList encNat) encBits).length_list'
  exact binary_add' (binary_div' hx (const 2)) (hb.ite (const 1) (const 0))

theorem step_time {inc : Increment} (h : ComputableInPolyTime inc encCall encBits) :
    ComputableInPolyTime (fun p : Call => step inc p.1 p.2) encCall encLevel := by
  have hx := fst encInput encLevel
  have ha := snd encInput encLevel
  have hj := unary_sub' ha.fst' (const 1)
  have hs := h.comp (hx.prod (hj.prod ha.snd'))
  exact hj.prod (advance_time.comp (ha.snd'.prod hs))

theorem finish_time : ComputableInPolyTime finish (encList encNat) encBits := by
  unfold finish
  apply mapToBitsWithInput id'
  exact (snd _ encNat).decide_eq' (const 1)

lemma advance_le (l : List ℕ) (s : List Bool) :
    (encList encNat (advance l s)).length ≤ (encList encNat l).length + 2*l.length := by
  suffices h : ∀ {m : ℕ} (v : Fin m → ℕ),
      (encList encNat (advance (List.ofFn v) s)).length ≤
        (encList encNat (List.ofFn v)).length + 2*m by
    simpa using h l.get
  intro m v
  simp only [advance,List.length_ofFn,tabulate_eq,lookup,length_encList,List.map_ofFn,
    Function.comp_def,List.sum_ofFn]
  have he : 2*m = ∑ _i : Fin m, 2 := by simp [mul_comm]
  rw [he,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h := length_encNat_mono (show v i / 2 + (if s.getD i.val false then 1 else 0) ≤
      v i + 1 by split <;> omega)
  have h' := h.trans (length_encNat_add_le (v i) 1)
  omega

lemma step_le (inc : Increment) (x : Input) (a : Level) :
    (encLevel (step inc x a)).length ≤ (encLevel a).length + 2*a.2.length := by
  simp only [encLevel,step,length_encProd,encUnary_apply,List.length_replicate]
  have h := advance_le a.2 (inc (x,a.1-1,a.2))
  omega

lemma iteration_le (inc : Increment) (x : Input) (a : Level) (i : ℕ) :
    (encLevel ((step inc x)^[i] a)).length ≤ (encLevel a).length + i*(2*a.2.length) ∧
      ((step inc x)^[i] a).2.length = a.2.length := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply',Nat.succ_mul,← Nat.add_assoc]
    constructor
    · refine (step_le inc x _).trans ?_
      rw [ih.2]
      exact Nat.add_le_add_right ih.1 _
    simp only [step,advance,List.length_map,List.length_range,ih.2]

theorem levels_time {inc : Increment} (h : ComputableInPolyTime inc encCall encBits) :
    ComputableInPolyTime (levels inc) encCall encBits := by
  have hx := fst encInput encLevel
  have ha := snd encInput encLevel
  have hu := unary_mul' (const 2) ha.snd'.length_list'
  have hb := ha.polyBounded_length.add (ha.fst'.polyBounded.mul hu.polyBounded)
  have hr := iterateWith (step := step inc) hx ha.fst' ha (step_time h) hb
    (fun p i hi => (iteration_le inc p.1 p.2 i).1.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _))
  exact finish_time.comp hr.snd'

variable {n m Λ : ℕ} {Cf : ℝ}

def Agrees (U : UniformProgram) (D : Reduction.Components Cf Λ) (inc : Increment)
    (G : Graph n m) (z p : QVector m) (T : Label m) (i : ℕ) :=
  ∀ (j : ℕ) (v : State m),
    inc (((point G z,List.ofFn p),maskOf T,i),j,List.ofFn v) =
      maskOf (((D.half m).increments G (walk G T) p (1/2) (2^i) j v).run
        (fun I => TightSearch.independent U (point G z,maskOf I)))

theorem advance_eq (v : State m) (J : Label m) :
    advance (List.ofFn v) (maskOf J) = List.ofFn (PrizeAlgorithm.next v J) := by
  simp only [advance,List.length_ofFn,tabulate_eq,lookup,mask_lookup,decide_eq_true_eq]
  rfl

theorem finish_eq (v : State m) : finish (List.ofFn v) = maskOf (support v) := by
  simp [finish,List.map_ofFn,Function.comp_def,maskOf,support]

theorem levels_eq {U : UniformProgram} {D : Reduction.Components Cf Λ} {inc : Increment}
    {G : Graph n m} {z p : QVector m} {T : Label m} {i : ℕ}
    (h : Agrees U D inc G z p T i) (j : ℕ) (v : State m) :
    levels inc (((point G z,List.ofFn p),maskOf T,i),j,List.ofFn v) =
      maskOf (((D.half m).levels G (walk G T) p (1/2) (2^i) j v).run
        (fun I => TightSearch.independent U (point G z,maskOf I))) := by
  induction j generalizing v with
  | zero => exact finish_eq v
  | succ j ih =>
    unfold Agrees at h
    simp only [levels,Function.iterate_succ_apply,step,Nat.add_sub_cancel,h,advance_eq,
      Half.levels,MoveSearch.Plan.run_bind]
    exact ih _

end ThinTrees.Runtime.PrizeLevels
