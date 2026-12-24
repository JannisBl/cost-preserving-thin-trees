module

public import ThinTrees.RuntimeHalfTables

@[expose] public section

/-! # Reducing halving to the construction of its two coefficient tables

Preparation depends only on the guess, active labels, endpoint order,
prizes and dyadic level. The level is recovered from the bit length
of the denominator. The table builder never receives a matroid, an
independence oracle, or the current move. -/

namespace ThinTrees.Runtime.Halving
open Marginal PrizeAlgorithm MoveSearch RuntimeMarginal
open Turing.MultiTapeTM ComputableInPolyTime DenseLP.Binary
open PrizeIncrement (Request encRequest)

abbrev Input := ℕ × List Bool × List PrizeWalk.Token × List ℚ × ℕ
abbrev encInput := encProd encNat (encProd encBits (encProd (encList PrizeWalk.encToken)
  (encProd encVec encUnary)))
abbrev Builder := Input → Tables

def Fast (build : Builder) := RunsInPolyTime encInput encTables build

def Constructs (build : Builder) : Prop :=
  ∀ {m : ℕ} (b : ℕ) (O : Label m) (l : List (Ends m)) (p : QVector m) (j : ℕ)
    (hi : Inputs b O l p (accuracy (1/2) j)),
    Describes O (accuracy (1/2) j) (prepareData (libraryOracles m) hi).val
      (build (b,maskOf O,l.map PrizeWalk.token,List.ofFn p,j))

variable (U : CostLP.IntegerCut.EK.UniformProgram) (P : DenseLP.Machine) (build : Builder)

def extract (x : Request) : Input :=
  let y := x.2.2.2.2
  (x.2.1,y.1,y.2.1,x.1.2,x.2.2.1.size - 1)

def run (x : Request) :=
  let y := x.2.2.2.2
  if valid (x.2.1,y.1,x.1.2,y.2.2) then execute U P x (build (extract x))
  else List.replicate y.1.length false

theorem extract_time : ComputableInPolyTime extract encRequest encInput := by
  have hx := id' (encIn := encRequest)
  have hy := hx.snd'.snd'.snd'.snd'
  have hj := unary_sub' (binary_size.comp hx.snd'.snd'.fst') (const 1)
  exact hx.snd'.fst'.prod (hy.fst'.prod (hy.snd'.fst'.prod (hx.fst'.snd'.prod hj)))

theorem run_time (h : Fast build) : ComputableInPolyTime (run U P build) encRequest encBits := by
  have hx := id' (encIn := encRequest)
  have hy := hx.snd'.snd'.snd'.snd'
  have hv := valid_time.comp (hx.snd'.fst'.prod (hy.fst'.prod (hx.fst'.snd'.prod hy.snd'.snd')))
  have ht := (runs_iff.mp h).comp extract_time
  have hrun := hv.ite ((execute_time U P).comp (hx.prod ht))
    ((bitsReplicate false).comp (length_bits.comp hy.fst'))
  unfold run
  simpa only [Function.comp_def,id_eq] using hrun

theorem agreement {Cf : ℝ} {Λ : ℕ} (D : Reduction.Components Cf Λ)
    (hd : ∀ m, (D.half m).run = (libraryOracles m).run) (hc : Constructs build) :
    PrizeIncrement.Implements U D (run U P build) := by
  intro n m G z p hz _ b k a O l ε _ hl hj
  obtain ⟨j,rfl,rfl⟩ := hj
  rw [hd,Oracles.run]
  by_cases hi : Inputs b O l p (accuracy (1/2) j)
  · simp only [dite_eq_left hi,run,(valid_iff _ _ _ hl).mpr hi,↓reduceIte,extract,
      Nat.size_pow,Nat.add_sub_cancel]
    exact execute_eq U P hz (hc b O l p j hi) hi.2.1 p b _ a l
  have hv := mt (valid_iff b p _ hl).mp hi
  simp only [run,ite_eq_right hv,dite_eq_right hi,mask_length,Plan.run]
  simp [maskOf]

end ThinTrees.Runtime.Halving
