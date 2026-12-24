module

public import ThinTrees.ExecSearchGrid
public import ThinTrees.ExecSearchControl
public import ThinTrees.ExecOracleLoop

@[expose] public section

/-! # Running the dyadic levels with a relative increment machine

The carried state uses the binary numerators from the cost specialization.
The height, the level precision, and the unary budget passed to the two
solvers now depend on the supplied accuracy. No oracle call is required
when the odd support is empty. -/

namespace ThinTrees.Runtime.ExecSearch
open Turing.MultiTapeTM ComputableInPolyTime
open Marginal PrizeAlgorithm Finset ExecOracle
open PrizeLevels (Level encLevel advance advance_time advance_eq finish finish_time finish_eq)
open PrizeIncrement (odds odds_time odds_eq halves halves_time halves_eq)

def request (c : Call) : Request :=
  let q := c.1.1
  let g := q.1.1.1
  let w := PrizeWalk.walk (g,c.1.2.1)
  let O := odds c.2.2
  ((q.1,2^c.1.2.2,2^c.2.1,halves c.2.2,O,PrizeWalk.endpoints g O w,accuracy q.2.1 c.2.1),
   allowance q.2.2 c.2.1)

def increments (inc : Increment) (o : Test) (c : Call) :=
  if decide ((Augmentation.edges (odds c.2.2)).length = 0) then List.replicate c.2.2.length false
  else inc o (request c)

def step (inc : Increment) (o : Test) (x : Trial) (a : Level) : Level :=
  let j := a.1 - 1
  (j,advance a.2 (increments inc o (x,j,a.2)))

def levels (inc : Increment) (o : Test) (c : Call) :=
  finish (((step inc o c.1)^[c.2.1] c.2).2)

theorem request_time : ComputableInPolyTime request encCall encRequest := by
  have hc := id' (encIn := encCall)
  have hq := hc.fst'.fst'
  have hg := hq.fst'.fst'.fst'
  have hw := PrizeWalk.walk_time.comp (hg.prod hc.fst'.snd'.fst')
  have ho := odds_time.comp hc.snd'.snd'
  have hl := PrizeWalk.endpoints_time.comp ((hg.prod ho).prod hw)
  have hb := binary_two_pow.comp hc.fst'.snd'.snd'
  have hk := binary_two_pow.comp hc.snd'.fst'
  have ha := halves_time.comp hc.snd'.snd'
  have he := accuracy_time.comp (hq.snd'.fst'.prod hc.snd'.fst')
  have hn := allowance_time.comp (hq.snd'.snd'.prod hc.snd'.fst')
  exact (hq.fst'.prod (hb.prod (hk.prod (ha.prod (ho.prod (hl.prod he)))))).prod hn

variable {inc : Increment}

theorem increments_time (hi : Relative inc encRequest encBits) :
    Relative (increments inc) encCall encBits := by
  have hv := (id' (encIn := encCall)).snd'.snd'
  have hl := Augmentation.edges_time.comp (odds_time.comp hv)
  exact Relative.branch (hl.length_list'.decide_eq' (const 0))
    (.pure ((bitsReplicate false).comp hv.length_list')) (hi.pre request_time)

theorem step_time (hi : Relative inc encRequest encBits) :
    Relative (fun o p => step inc o p.1 p.2) encCall encLevel := by
  have hx := fst encTrial encLevel
  have ha := snd encTrial encLevel
  have hj := unary_sub' ha.fst' (const 1)
  have hs := (increments_time hi).pre (hx.prod (hj.prod ha.snd'))
  exact (Relative.pure hj).prod (((Relative.pure ha.snd').prod hs).post advance_time)

lemma iteration_le (inc : Increment) (o : Test) (x : Trial) (a : Level) (i : ℕ) :
    (encLevel ((step inc o x)^[i] a)).length ≤ (encLevel a).length + i*(2*a.2.length) :=
  (PrizeLevels.iteration_le
    (fun c => increments inc o (((c.1.1,x.1.2),c.1.2),c.2)) (x.1.1,x.2) a i).1

theorem levels_time (hi : Relative inc encRequest encBits) :
    Relative (levels inc) encCall encBits := by
  have ha : ComputableInPolyTime (fun c : Call => c.2) encCall encLevel := snd _ _
  have hu := unary_mul' (const 2) ha.snd'.length_list'
  have hb := ha.polyBounded_length.add (ha.fst'.polyBounded.mul hu.polyBounded)
  have hs : Relative (fun o (p : Call × Level) => step inc o p.1.1 p.2)
      (encProd encCall encLevel) encLevel :=
    (step_time hi).pre (((fst encCall encLevel).fst').prod (snd _ _))
  have hr := Relative.iterateWith (step := fun o (c : Call) => step inc o c.1)
    (count := fun c => c.2.1) (init := fun c => c.2) ha.fst' ha hs hb
    (fun o c i h => (iteration_le inc o c.1 c.2 i).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _))
  unfold levels
  exact hr.snd'.post finish_time

variable {Λ n m : ℕ} {A : ∀ m, Half m Λ} {G : Graph (n+1) m}
  {T : Label m} {η : ℚ} {k : ℕ}

theorem increments_eq (hi : Implements A inc) (hw : ∀ v, v ∈ walk G T)
    (he : 0 < η) (hk : η⁻¹ ≤ (k:ℚ)) (d p : QVector m) (o : Test) (i j : ℕ) (v : State m) :
    increments inc o ((((point G d,List.ofFn p),η,k),maskOf T,i),j,List.ofFn v) =
      maskOf (((A m).increments G (walk G T) p η (2^i) j v).run
        (fun I => o (maskOf I))) := by
  simp only [increments,odds_eq,Augmentation.edges_mask,List.length_map,Finset.length_sort,
    Finset.card_eq_zero,decide_eq_true_eq,Half.increments]
  by_cases ho : oddSet v = ∅
  · simp [ho,MoveSearch.Plan.run,maskOf]
  have hl := (endpoints_spec G _ hw (oddSet v)).1
  simp only [ite_eq_right ho,request,halves_eq,odds_eq]
  change inc o (((point G d,List.ofFn p),2^i,2^j,List.ofFn (base v),maskOf (oddSet v),
    PrizeWalk.endpoints (graph G) (maskOf (oddSet v)) (PrizeWalk.walk (graph G,maskOf T)),
    accuracy η j),allowance k j) = _
  rw [PrizeWalk.walk_eq,PrizeWalk.endpoints_eq]
  exact hi G d p o _ _ _ _ _ _ _ ho hl (by unfold accuracy; positivity) (allowance_spec η k hk j)

theorem levels_eq (hi : Implements A inc) (hw : ∀ v, v ∈ walk G T)
    (he : 0 < η) (hk : η⁻¹ ≤ (k:ℚ)) (d p : QVector m) (o : Test) (i j : ℕ) (v : State m) :
    levels inc o ((((point G d,List.ofFn p),η,k),maskOf T,i),j,List.ofFn v) =
      maskOf (((A m).levels G (walk G T) p η (2^i) j v).run
        (fun I => o (maskOf I))) := by
  induction j generalizing v with
  | zero => exact finish_eq v
  | succ j ih =>
    simp only [levels,Function.iterate_succ_apply,step,Nat.add_sub_cancel,
      increments_eq hi hw he hk,advance_eq,Half.levels,MoveSearch.Plan.run_bind]
    exact ih _

end ThinTrees.Runtime.ExecSearch
