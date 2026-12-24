module

public import ThinTrees.ExecOracleDecision
public import ThinTrees.ExecSearch
public import ThinTrees.ExecReduction

@[expose] public section

/-! # An odd-set increment at any accuracy with an independence oracle

The point and the graph are carried along as input data. Independence
of the trial moves is determined exclusively by the supplied oracle.
The numerical calculations make no independence queries. -/

namespace ThinTrees.Runtime.ExecPrize
open Marginal PrizeAlgorithm MoveSearch Turing.MultiTapeTM ComputableInPolyTime
open ExecOracle (Test Relative)
open ExecSearch (Request encRequest)
open PrizeWalk (token)

variable (M : DenseLP.Machine)

def readInput (x : Request) : Input :=
  let y := x.1.2.2.2.2
  (x.1.2.1,y.1,y.2.1,x.1.1.2,y.2.2,x.2)

def stage (o : Test) (x : Request) :=
  let y := readInput x
  ExecTerminal.retain M (form y)
    (ExecOracle.run M o (scores ExecTemplate.build y,x.1.1.1,x.1.2.2.1,x.1.2.2.2.1))

def increment (o : Test) (x : Request) :=
  let y := x.1.2.2.2.2
  if Halving.valid (x.1.2.1,y.1,x.1.1.2,y.2.2) then stage M o x
  else List.replicate y.1.length false

theorem read_time : ComputableInPolyTime readInput encRequest encInput := by
  have h := id' (encIn := encRequest)
  have hx := h.fst'
  have hy := hx.snd'.snd'.snd'.snd'
  exact hx.snd'.fst'.prod (hy.fst'.prod (hy.snd'.fst'.prod
    (hx.fst'.snd'.prod (hy.snd'.snd'.prod h.snd'))))

theorem increment_time : Relative (increment M) encRequest encBits := by
  have hx := fst PrizeIncrement.encRequest encUnary
  have hy := hx.snd'.snd'.snd'.snd'
  have hv := Halving.valid_time.comp (hx.snd'.fst'.prod (hy.fst'.prod (hx.fst'.snd'.prod hy.snd'.snd')))
  have hs := (scores_time _ ExecTemplate.build_time).comp read_time
  have hd := (ExecOracle.run_time M).pre (hs.prod
    (hx.fst'.fst'.prod (hx.snd'.snd'.fst'.prod hx.snd'.snd'.snd'.fst')))
  have he := ((Relative.pure (form_time.comp read_time)).prod hd).post
    (ExecTerminal.retain_time M (fst Halving.encForm encBits) (snd Halving.encForm encBits))
  exact Relative.branch hv he (Relative.pure ((bitsReplicate false).comp (length_bits.comp hy.fst')))

variable {m n b v : ℕ} {O : Label m} {l : List (Ends m)} {p : QVector m} {ε : ℚ}

theorem stage_eq (G : Graph (n+1) m) (d : QVector m) (o : Test)
    (hi : Inputs b O l p ε) (hv : ε⁻¹ ≤ (v:ℚ)) (k : ℕ) (a : State m) :
    stage M o (Halving.request G d p b k a O l ε,v) =
      maskOf (((cfg M ExecTemplate.build hi).plan ((libraryOracles m).searcher k)
        k a p ε).run (fun I => o (maskOf I))) := by
  let x := (b,maskOf O,l.map token,List.ofFn p,ε,v)
  have hs := scores_good _ M (compiles M) hi hv
  have hr := ExecOracle.run_eq M (o := o) (f := fun I => o (maskOf I))
    (point G d) (fun _ => rfl) hs k a O rfl
  have hf : form x = data b O l p ε := form_eq hv
  change ExecTerminal.retain M (form x)
    (ExecOracle.run M o (ExecOracle.context (point G d) (scores ExecTemplate.build x) k a)) = _
  rw [hr,hf,ExecTerminal.retain_eq M (model hi) (ord hi) hi.2.1 (setup hi) (terminal hi)]
  simp only [Parameters.plan,Plan.run_bind,Plan.run]
  rfl

theorem implements {Λ : ℕ} (A : ∀ m, Half m Λ)
    (hd : ∀ m, (A m).run = plan M ExecTemplate.build) :
    ExecSearch.Implements A (increment M) := by
  intro n m G d p o b k a O l ε v _ hl _ hv
  rw [hd,plan]
  by_cases hi : Inputs b O l p ε
  · have ht := (Halving.valid_iff _ _ _ hl).mpr hi
    simp only [dite_eq_left hi,increment,Halving.request,ht,↓reduceIte]
    exact stage_eq M G d o hi hv k a
  have ht := mt (Halving.valid_iff b p _ hl).mp hi
  simp only [increment,Halving.request,ite_eq_right ht,dite_eq_right hi,mask_length,Plan.run]
  simp [maskOf]

end ThinTrees.Runtime.ExecPrize
