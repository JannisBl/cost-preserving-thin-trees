module

public import ThinTrees.ExecAdaptiveProof
public import ThinTrees.ExecOracleDecision

@[expose] public section

/-! # Online sign responses and the terminal deletion machine

The mutable state is two bit masks. The supplier sends just two indices per
move. Neither the move tree nor the later moves are inputs to a response.
The fold is a separate machine for replaying a recorded interaction.
-/

namespace ThinTrees.ExecAdaptive
open ThinTrees.Runtime Runtime.ExecPrize Marginal PrizeAlgorithm MoveSearch
open Turing.MultiTapeTM ComputableInPolyTime
open Runtime.Decision (Masks encMasks)

abbrev State := Input × Masks
abbrev encState := encProd encInput encMasks
abbrev Step := State × Rank.Choice
abbrev encStep := encProd encState Rank.encChoice
abbrev Record := Input × List Rank.Choice
abbrev encRecord := encProd encInput (encList Rank.encChoice)

def start (x : Input) : Masks := (x.2.1,List.replicate x.2.1.length false)

variable (M : DenseLP.Machine)

def respond (x : Input) (s : Masks) (t : Rank.Choice) : Masks :=
  Decision.select M ((scores ExecTemplate.build x,default,0,
    List.replicate x.2.1.length 0),s) t

def close (z : State) := ExecTerminal.retain M (form z.1) z.2.2

def play (z : Record) := z.2.foldl (respond M z.1) (start z.1)

def run (z : Record) := close M (z.1,play M z)

theorem start_time : ComputableInPolyTime start encInput encMasks := by
  have h := (id' (encIn := encInput)).snd'.fst'
  exact h.prod ((bitsReplicate false).comp (length_bits.comp h))

theorem respond_time : ComputableInPolyTime
    (fun z : Step => respond M z.1.1 z.1.2 z.2) encStep encMasks := by
  have h := fst encState Rank.encChoice
  have hs := (scores_time _ ExecTemplate.build_time).comp h.fst'
  have hu := length_bits.comp h.fst'.snd'.fst'
  have hv := replicate hu (const (encOut := encNat) 0)
  exact (Decision.select_time M).comp
    (((hs.prod ((const default).prod ((const 0).prod hv))).prod h.snd').prod (snd _ _))

theorem close_time : ComputableInPolyTime (close M) encState encBits :=
  ExecTerminal.retain_time M (form_time.comp (fst _ _)) (snd encInput encMasks).snd'

theorem respond_size (x : Input) (s : Masks) (t : Rank.Choice) :
    (encMasks (respond M x s t)).length = (encMasks s).length := by
  simp only [respond,Decision.select,Rank.fixed,Bool.false_eq_true,↓reduceIte]
  split_ifs <;> simp [Runtime.Forest.erase,Augmentation.proposal]

theorem play_time : ComputableInPolyTime (play M) encRecord encMasks := by
  have hx := fst encInput (encList Rank.encChoice)
  have hs := start_time.comp hx
  refine foldlWith_inv (step := respond M) hx (snd _ _) hs (respond_time M)
    (fun z s => (encMasks s).length = (encMasks (start z.1)).length) (fun _ => rfl)
    (fun _ _ _ _ he => (respond_size M _ _ _).trans he) hs.polyBounded_length
    (fun _ _ he => he.le)

theorem run_time : RunsInPolyTime encRecord encBits (run M) :=
  runs_iff.mpr ((close_time M).comp ((fst _ _).prod (play_time M)))

variable {m b n : ℕ} {O : Label m} {l : List (Ends m)} {p : QVector m} {ε : ℚ}
    {L : List (Trial m)} {U R S : Label m}

def input (b : ℕ) (O : Label m) (l : List (Ends m)) (p : QVector m) (ε : ℚ) (n : ℕ) :
    Input := (b,maskOf O,l.map PrizeWalk.token,List.ofFn p,ε,n)

theorem start_eq :
    start (input b O l p ε n) = (maskOf O,maskOf (∅ : Label m)) := by
  simp [start,input,maskOf]

variable (hi : Inputs b O l p ε) (hn : ε⁻¹ ≤ (n:ℚ))

include hn in
theorem respond_eq (U R : Label m) (t : Trial m) :
    respond M (input b O l p ε n) (maskOf U,maskOf R) (Rank.choice t) =
      (maskOf (rest U t),maskOf (selected (estimator M hi) U R t)) := by
  have h := ExecOracle.select_eq M default (scores_good _ M (compiles M) hi hn)
    0 (fun _ => 0) U R t
  simpa only [respond,input,mask_length,List.ofFn_const,estimator] using h

include hn in
theorem close_eq (S : Label m) :
    close M (input b O l p ε n,maskOf (∅ : Label m),maskOf S) =
      maskOf (retained (cfg M ExecTemplate.build hi).solve ε S) := by
  simp only [close,input,form_eq hn]
  exact ExecTerminal.retain_eq M (model hi) (ord hi) hi.2.1 (setup hi) (terminal hi) S

include hn in
theorem Path.fold_eq (path : Path (estimator M hi) U R L S) :
    (L.map Rank.choice).foldl (respond M (input b O l p ε n)) (maskOf U,maskOf R) =
      (maskOf (∅ : Label m),maskOf S) := by
  induction path with
  | done => rfl
  | next _ _ _ ih => rw [List.map_cons,List.foldl_cons,respond_eq M hi hn]; exact ih

include hn in
theorem Path.run_eq (path : Path (estimator M hi) O ∅ L S) :
    run M (input b O l p ε n,L.map Rank.choice) =
      maskOf (retained (cfg M ExecTemplate.build hi).solve ε S) := by
  rw [run,play,start_eq,path.fold_eq M hi hn,close_eq M hi hn]

end ThinTrees.ExecAdaptive
