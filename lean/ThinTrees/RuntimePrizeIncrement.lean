module

public import ThinTrees.RuntimePrizeWalk
public import ThinTrees.RuntimePrizeSearch

@[expose] public section

/-! # Inputs to the odd-coordinate routine

The two powers of two are written in binary. The tree walk is needed
only for ordering endpoint symbols. The empty odd set requires no call
to the signing routine.
-/

namespace ThinTrees.Runtime.PrizeIncrement
open Turing.MultiTapeTM ComputableInPolyTime
open Marginal PrizeAlgorithm RuntimeMarginal CostLP.IntegerCut.EK Finset
open PrizeLevels (Call encCall Increment Agrees)

abbrev Request := SignedInput × ℕ × ℕ × List ℕ × List Bool × List PrizeWalk.Token × ℚ
abbrev encRequest := encProd encSignedInput (encProd encNat (encProd encNat (encProd
  (encList encNat) (encProd encBits (encProd (encList PrizeWalk.encToken) encRat)))))
abbrev Machine := Request → List Bool

variable {n m Λ : ℕ} {Cf : ℝ}

def Implements (U : UniformProgram) (D : Reduction.Components Cf Λ) (run : Machine) : Prop :=
  ∀ {n m} (G : Graph (n+1) m) (z p : QVector m), real z ∈ G.poly → (∀ e, 0 ≤ p e) →
    ∀ (b k : ℕ) (a : State m) (O : Label m) (l : List (Ends m)) (ε : ℚ),
      O ≠ ∅ → ListsPairs O l →
      (∃ j : ℕ, k = 2^j ∧ ε = accuracy (1/2) j) →
      run ((point G z,List.ofFn p),b,k,List.ofFn a,maskOf O,l.map PrizeWalk.token,ε) =
        maskOf (((D.half m).run b k a O l p ε).run
          (fun I => TightSearch.independent U (point G z,maskOf I)))

def odds (x : List ℕ) := x.map fun i => decide (i % 2 = 1)
def halves (x : List ℕ) := x.map fun i => i / 2

def request (c : Call) : Request :=
  let g := c.1.1.1.1
  let w := PrizeWalk.walk (g,c.1.2.1)
  let O := odds c.2.2
  (c.1.1,2^c.1.2.2,2^c.2.1,halves c.2.2,O,PrizeWalk.endpoints g O w,accuracy (1/2) c.2.1)

def increments (run : Machine) : Increment := fun c =>
  if (Augmentation.edges (odds c.2.2)).length = 0 then List.replicate c.2.2.length false
  else run (request c)

theorem odds_time : ComputableInPolyTime odds (encList encNat) encBits := by
  unfold odds
  apply mapToBitsWithInput id'
  exact (binary_mod' (snd _ encNat) (const 2)).decide_eq' (const 1)

theorem halves_time : ComputableInPolyTime halves (encList encNat) (encList encNat) := by
  unfold halves
  apply mapWithInput id'
  exact binary_div' (snd _ encNat) (const 2)

theorem accuracy_time : ComputableInPolyTime (accuracy (1/2)) encUnary encRat := by
  have hj := rat_natCast.comp unary_to_binary
  exact rat_div' (const (1/2))
    (rat_mul' (const 16) (rat_pow' (rat_add' hj (const 1)) (const 2)))

theorem request_time : ComputableInPolyTime request encCall encRequest := by
  have hc := id' (encIn := encCall)
  have hx := hc.fst'.fst'
  have hg := hx.fst'.fst'
  have hw := PrizeWalk.walk_time.comp (hg.prod hc.fst'.snd'.fst')
  have ho := odds_time.comp hc.snd'.snd'
  have hl := PrizeWalk.endpoints_time.comp ((hg.prod ho).prod hw)
  have hb := binary_two_pow.comp hc.fst'.snd'.snd'
  have hk := binary_two_pow.comp hc.snd'.fst'
  have ha := halves_time.comp hc.snd'.snd'
  have he := accuracy_time.comp hc.snd'.fst'
  exact hx.prod (hb.prod (hk.prod (ha.prod (ho.prod (hl.prod he)))))

theorem increments_time {run : Machine} (h : ComputableInPolyTime run encRequest encBits) :
    ComputableInPolyTime (increments run) encCall encBits := by
  have hv := (id' (encIn := encCall)).snd'.snd'
  have hl := Augmentation.edges_time.comp (odds_time.comp hv)
  exact ite_decide (hl.length_list'.decide_eq' (const 0))
    ((bitsReplicate false).comp hv.length_list') (h.comp request_time)

lemma odds_eq (v : State m) : odds (List.ofFn v) = maskOf (oddSet v) := by
  simp [odds,List.map_ofFn,Function.comp_def,maskOf,oddSet]

lemma halves_eq (v : State m) : halves (List.ofFn v) = List.ofFn (base v) := by
  rw [halves,List.map_ofFn]
  rfl

variable {U : UniformProgram} {D : Reduction.Components Cf Λ} {run : Machine}
    {G : Graph (n+1) m} {z p : QVector m}

theorem increments_eq (h : Implements U D run) (hz : real z ∈ G.poly) (hp : ∀ e, 0 ≤ p e)
    (T : Label m) (hw : ∀ v, v ∈ walk G T) (i : ℕ) :
    Agrees U D (increments run) G z p T i := by
  intro j v
  simp only [increments,odds_eq,Augmentation.edges_mask,List.length_map,Finset.length_sort,
    Finset.card_eq_zero,Half.increments]
  by_cases ho : oddSet v = ∅
  · simp [ho,MoveSearch.Plan.run,maskOf]
  have hl := (endpoints_spec G _ hw (oddSet v)).1
  simp only [ite_eq_right ho,request,halves_eq,odds_eq]
  change run ((point G z,List.ofFn p),2^i,2^j,List.ofFn (base v),maskOf (oddSet v),
    PrizeWalk.endpoints (graph G) (maskOf (oddSet v)) (PrizeWalk.walk (graph G,maskOf T)),
    accuracy (1/2) j) = _
  rw [PrizeWalk.walk_eq,PrizeWalk.endpoints_eq]
  exact h G z p hz hp _ _ _ _ _ _ ho hl ⟨j,rfl,rfl⟩

theorem agreement (h : Implements U D run) : PrizeSearch.Implements U D (increments run) := by
  intro n m G z p hz hp i _
  have hw := (walk_spec G (by omega) ((D.tree n m G).spec z hz).1.1.1).1
  exact increments_eq h hz hp _ hw i

end ThinTrees.Runtime.PrizeIncrement
