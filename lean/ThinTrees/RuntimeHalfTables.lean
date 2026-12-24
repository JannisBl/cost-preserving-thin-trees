module

public import ThinTrees.RuntimeHalfGuard
public import ThinTrees.RuntimeEntropyRetained
public import ThinTrees.RuntimePrizeIncrement

@[expose] public section

/-! # Executing one prepared relaxation

The two tables are prepared once before any independence decisions.
The signed threshold and terminal programs are reconstructed by the
machines from the current masks. The identity below applies to every
prepared relaxation, with the same choice of coordinates as the
mathematical solvers. -/

namespace ThinTrees.Runtime.Halving
open Marginal PrizeAlgorithm Midpoint MoveSearch
open Midpoint.SDP.Ellipsoid (ground? ground_some)
open Turing.MultiTapeTM ComputableInPolyTime DenseLP.Binary
open PrizeIncrement (Request encRequest)

abbrev Tables := Decision.MatrixData × RuntimeRetained.Description
abbrev encTables := encProd Decision.encMatrix RuntimeRetained.encDescription

variable {m n : ℕ} {O : Label m} {l : List (Ends m)} {p : QVector m} {b : ℕ} {ε : ℚ}

/-- Concrete entries required by the two numerical controllers. -/
def Describes (O : Label m) (ε : ℚ) (cfg : Parameters O) (y : Tables) : Prop :=
  ∃ (F D : Type) (_ : Fintype F) (_ : Fintype D)
    (A : Program (↥O × Bool) ↥O F D) (g : ↥O × Bool) (c : ℚ),
    (∀ R, A.Data (signs O R)) ∧ Threshold.Coeffs A ∧
    (ε:ℝ) = A.ε ∧ (c:ℝ) = A.C ∧ A.M ≤ (cfg.M:ℝ) ∧ ground? A = some g ∧
    cfg.tests = (libraryOracles m).tests A ∧ cfg.solve = (libraryOracles m).solve A ∧
    y = (Decision.data A ε cfg.M cfg.r,RuntimeRetained.description A g c)

/-- Existence of the finite data alone gives no time bound for preparing them. -/
theorem tables_exist (hi : Inputs b O l p ε) :
    ∃ y, Describes O ε (prepareData (libraryOracles m) hi).val y := by
  obtain ⟨F,D,hF,hD,A,ord,hs,_,_,_,hl,hr,_,_,_,he,hq,hM,_,ht,hsol⟩ :=
    (prepareData (libraryOracles m) hi).property
  obtain ⟨i,hi'⟩ := hi.2.1
  obtain ⟨g,hg⟩ := ground_some A (⟨i,hi'⟩,false)
  obtain ⟨c,hc⟩ := hq.1
  exact ⟨_,F,D,hF,hD,A,g,c,program_data A hs hl hr,coeffs A hq,he,hc,hM.ge,hg,ht,hsol,rfl⟩

variable (U : CostLP.IntegerCut.EK.UniformProgram) (P : DenseLP.Machine)

def job (x : Request) (y : Tables) : Decision.Context :=
  (((x.1.2,x.2.2.2.2.1),y.1),x.1.1,x.2.2.1,x.2.2.2.1)

def execute (x : Request) (y : Tables) :=
  RuntimeRetained.retain P y.2 (Decision.run U P (job x y)) x.2.2.2.2.2.2

theorem job_time : ComputableInPolyTime (fun p : Request × Tables => job p.1 p.2)
    (encProd encRequest encTables) Decision.encContext := by
  have hx := fst encRequest encTables
  have hk := hx.snd'.snd'
  exact ((hx.fst'.snd'.prod hk.snd'.snd'.fst').prod (snd encRequest encTables).fst').prod
    (hx.fst'.fst'.prod (hk.fst'.prod hk.snd'.fst'))

theorem execute_time : ComputableInPolyTime (fun p : Request × Tables => execute U P p.1 p.2)
    (encProd encRequest encTables) encBits := by
  have hx := fst encRequest encTables
  have hr := (runs_iff.mp (Decision.run_time U P)).comp job_time
  exact RuntimeRetained.retain_time P (snd encRequest encTables).snd' hr
    hx.snd'.snd'.snd'.snd'.snd'.snd'

def request (G : Graph (n+1) m) (z p : QVector m) (b k : ℕ)
    (a : State m) (O : Label m) (l : List (Ends m)) (ε : ℚ) : Request :=
  ((point G z,List.ofFn p),b,k,List.ofFn a,maskOf O,l.map PrizeWalk.token,ε)

theorem execute_eq {G : Graph (n+1) m} {z : QVector m} (hz : real z ∈ G.poly)
    {cfg : Parameters O} {y : Tables} (ht : Describes O ε cfg y) (ho : O.Nonempty)
    (p : QVector m) (b k : ℕ) (a : State m) (l : List (Ends m)) :
    execute U P (request G z p b k a O l ε) y =
      maskOf ((cfg.plan ((libraryOracles m).searcher k) k a p ε).run
        (fun I => TightSearch.independent U (point G z,maskOf I))) := by
  obtain ⟨F,D,hF,hD,A,g,c,hd,hq,he,hc,hM,hg,hest,hsol,rfl⟩ := ht
  let d : Decision.Scores := ((List.ofFn p,maskOf O),Decision.data A ε cfg.M cfg.r)
  have hs := Decision.exact_scores P A cfg.r p hd hq he hM ho
  have hr := Decision.run_eq U P hz hs k a O rfl
  change RuntimeRetained.retain P (RuntimeRetained.description A g c)
    (Decision.run U P (Decision.context G z d k a)) ε = _
  simp only [d,hr,RuntimeRetained.retain_eq P A g hc he hg,Parameters.plan,Plan.run_bind,
    Plan.run,hest,hsol]

end ThinTrees.Runtime.Halving
