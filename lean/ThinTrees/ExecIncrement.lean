module

public import ThinTrees.ExecScores

@[expose] public section

/-! # The deterministic odd-set increment for tree faces

Recover the unary budget from the length of the binary level multiplier.
The guard, choice of signs and terminal deletion are each executed on
encoded inputs. -/

namespace ThinTrees.Runtime.ExecPrize
open Marginal PrizeAlgorithm MoveSearch Turing.MultiTapeTM ComputableInPolyTime
open PrizeIncrement (Request encRequest)
open PrizeWalk (token)

variable (U : CostLP.IntegerCut.EK.UniformProgram) (M : DenseLP.Machine)
  (build : Halving.Form → RuntimeThreshold.Description)

def extract (x : Request) : Input :=
  let y := x.2.2.2.2
  (x.2.1,y.1,y.2.1,x.1.2,y.2.2,PrizeRows.factor (x.2.2.1.size - 1))

def execute (x : Request) :=
  let y := extract x
  ExecTerminal.retain M (form y)
    (Decision.run U M (scores build y,x.1.1,x.2.2.1,x.2.2.2.1))

def run (x : Request) :=
  let y := x.2.2.2.2
  if Halving.valid (x.2.1,y.1,x.1.2,y.2.2) then execute U M build x
  else List.replicate y.1.length false

theorem extract_time : ComputableInPolyTime extract encRequest encInput := by
  have hx := id' (encIn := encRequest)
  have hy := hx.snd'.snd'.snd'.snd'
  have hj := unary_sub' (binary_size.comp hx.snd'.snd'.fst') (const 1)
  exact hx.snd'.fst'.prod (hy.fst'.prod (hy.snd'.fst'.prod
    (hx.fst'.snd'.prod (hy.snd'.snd'.prod (PrizeRows.factor_time.comp hj)))))

theorem run_time (ht : ComputableInPolyTime build Halving.encForm RuntimeThreshold.encDescription) :
    ComputableInPolyTime (run U M build) encRequest encBits := by
  have hx := id' (encIn := encRequest)
  have hy := hx.snd'.snd'.snd'.snd'
  have hv := Halving.valid_time.comp (hx.snd'.fst'.prod (hy.fst'.prod (hx.fst'.snd'.prod hy.snd'.snd')))
  have hs := (scores_time build ht).comp extract_time
  have hd := (runs_iff.mp (Decision.run_time U M)).comp (hs.prod
    (hx.fst'.fst'.prod (hx.snd'.snd'.fst'.prod hx.snd'.snd'.snd'.fst')))
  have he := ExecTerminal.retain_time M (form_time.comp extract_time) hd
  have hrun := hv.ite he ((bitsReplicate false).comp (length_bits.comp hy.fst'))
  unfold run execute
  simpa only [Function.comp_def,id_eq] using hrun

variable {m n b : ℕ} {O : Label m} {l : List (Ends m)} {p : QVector m}

theorem execute_eq (ht : Compiles M build) {G : Graph (n+1) m} {z : QVector m}
    (hz : real z ∈ G.poly) (j : ℕ) (hi : Inputs b O l p (accuracy (1/2) j)) (a : State m) :
    execute U M build (Halving.request G z p b (2^j) a O l (accuracy (1/2) j)) =
      maskOf (((cfg M build hi).plan ((libraryOracles m).searcher (2^j))
        (2^j) a p (accuracy (1/2) j)).run
          (fun I => TightSearch.independent U (point G z,maskOf I))) := by
  let ε := accuracy (1/2) j
  let x := (b,maskOf O,l.map token,List.ofFn p,ε,PrizeRows.factor j)
  have hn : ε⁻¹ ≤ (PrizeRows.factor j:ℚ) := (PrizeRows.inv_accuracy j).le
  have hs := scores_good build M ht hi hn
  have hr := Decision.run_eq U M hz hs (2^j) a O rfl
  have hx : extract (Halving.request G z p b (2^j) a O l ε) = x := by
    simp only [extract,Halving.request,Nat.size_pow,Nat.add_sub_cancel]; rfl
  unfold execute
  rw [hx]
  change ExecTerminal.retain M (form x)
    (Decision.run U M (Decision.context G z (scores build x) (2^j) a)) = _
  have hf : form x = data b O l p ε := form_eq hn
  rw [hr,hf,ExecTerminal.retain_eq M (model hi) (ord hi) hi.2.1 (setup hi) (terminal hi)]
  simp only [Parameters.plan,Plan.run_bind,Plan.run]
  rfl

theorem agreement {Cf : ℝ} {Λ : ℕ} (D : Reduction.Components Cf Λ)
    (hd : ∀ m, (D.half m).run = plan M build) (ht : Compiles M build) :
    PrizeIncrement.Implements U D (run U M build) := by
  intro n m G z p hz _ b k a O l ε _ hl hj
  obtain ⟨j,rfl,rfl⟩ := hj
  rw [hd,plan]
  by_cases hi : Inputs b O l p (accuracy (1/2) j)
  · simp only [dite_eq_left hi,run,(Halving.valid_iff _ _ _ hl).mpr hi,↓reduceIte]
    exact execute_eq U M build ht hz j hi a
  have hv := mt (Halving.valid_iff b p _ hl).mp hi
  simp only [run,ite_eq_right hv,dite_eq_right hi,mask_length,Plan.run]
  simp [maskOf]

end ThinTrees.Runtime.ExecPrize
