module

public import ThinTrees.CostTime

@[expose] public section

/-! # Adaptive cost queries of the marginal algorithm

Recording the objectives, rather than just their answers, retains
repeated queries. Each loop charges the full zero-row scan and, on an
active iteration, the full construction of the controller's input.
The final basic LP uses only the explicitly stored labels.
-/

namespace ThinTrees.Marginal
open Finset

variable {m n : ℕ} {G : Graph n m} {C : ℝ} {x : QVector m}
  {oracle : QVector m → Label m}

structure Log (m : ℕ) where
  trees : List (Label m)
  objectives : List (QVector m)
  coordinates : ℕ

/-- Counts coordinate visits for the row tests and normal rows supplied
to the ellipsoid controller. It is harmless to scan after finding zero. -/
def traced (D : Ellipsoid) (x : QVector m) (oracle : QVector m → Label m) : ℕ → Log m
  | 0 => ⟨[],[],0⟩
  | t+1 =>
    let A := traced D x oracle t
    let work := A.trees.length*m
    if ∃ T ∈ A.trees, normal x T = 0 then
      ⟨A.trees,A.objectives,A.coordinates + work⟩
    else
      let c := D.ask (bits x + 1) (A.trees.map (normal x))
      ⟨oracle c :: A.trees,c :: A.objectives,A.coordinates + work + work⟩

theorem traced_spec (D : Ellipsoid) (x : QVector m) (oracle : QVector m → Label m)
    (t : ℕ) (ht : t ≤ limit D x) :
    let A := traced D x oracle t
    A.trees = collect D x oracle t ∧ A.objectives.map oracle = A.trees ∧
    A.trees.length ≤ t ∧ (∀ c ∈ A.objectives, Encoded (limit D x) c) ∧
    A.coordinates ≤ t * (2 * (limit D x*m)) := by
  induction t with
  | zero => simp [traced,collect]
  | succ t ih =>
    let A := traced D x oracle t
    obtain ⟨he,hm,hl,hb,hc⟩ := ih (Nat.le_of_succ_le ht)
    have hw : A.trees.length*m ≤ limit D x*m :=
      Nat.mul_le_mul_right _ (hl.trans (Nat.le_of_succ_le ht))
    have hq : Encoded (limit D x) (D.ask (bits x+1) (A.trees.map (normal x))) := by
      apply D.query
      · rw [List.length_map]
        exact hl.trans_lt ht
      intro v hv
      obtain ⟨T,_,rfl⟩ := List.mem_map.mp hv
      exact normal_bits _ _
    rw [traced,collect,← he,Nat.succ_mul]
    change A.trees = _ at he
    change A.objectives.map oracle = A.trees at hm
    change A.trees.length ≤ t at hl
    change A.coordinates ≤ _ at hc
    by_cases h : ∃ T ∈ A.trees, normal x T = 0
    · simp only [show traced D x oracle t = A from rfl, h,ite_true]
      exact ⟨trivial,hm,by omega,hb,by omega⟩
    simp only [show traced D x oracle t = A from rfl,h,ite_false,List.map_cons,List.length_cons,hm]
    refine ⟨trivial,trivial,by omega,?_,by omega⟩
    intro c hmem
    rcases List.mem_cons.mp hmem with rfl|h'
    · exact hq
    exact hb _ h'

/-- A padded 0/1 incidence matrix, one normalization row and a
nonnegative variable for each retained label. The last column is
the rational right hand side. -/
def basicTable (m b k : ℕ) := (m+1)*(k+1)*(2*b+4) + k

def basicCalls (x : QVector m) (A : List (Label m)) :=
  if ∃ T ∈ A, normal x T = 0 then 0 else 1

theorem finish_calls (lp : BasicLP) (x : QVector m) (A : List (Label m)) :
    (basicCalls x A = 0 ∧ finish lp x A = ⟨columns x A,fun _ => 1⟩) ∨
    (basicCalls x A = 1 ∧ finish lp x A = lp.solve x (columns x A)) := by
  unfold basicCalls finish
  split <;> simp

/-- Write each label as m bits followed by its numerator, sign and
positive denominator. The result omits the zero columns. -/
def resultSize (z : Result m) := ∑ T ∈ z.support, (m + 2 * width (z.weight T) + 2)

def resultBound (m b : ℕ) := (m+1)*(m+2*Basic.weightBits m b+2)

theorem result_size {z : Result m} {S : Finset (Label m)} (hb : Basic x S z)
    (hs : z.support.card ≤ max 1 m) : resultSize z ≤ resultBound m (bits x) := by
  have h : z.support.card ≤ m+1 := by omega
  unfold resultSize resultBound
  calc
    _ ≤ ∑ _T ∈ z.support, (m+2*Basic.weightBits m (bits x)+2) := by
      refine sum_le_sum fun T hT => ?_
      have := hb.weight_width hs T hT
      gcongr
    _ ≤ _ := by rw [sum_const,smul_eq_mul]; gcongr

/-- This includes every repeated master query even when the same tree
is returned by several signed objectives. -/
structure Master (D : Ellipsoid) (basic : BasicLP) (x : QVector m)
    (oracle : QVector m → Label m) : Prop where
  records : let A := traced D x oracle (limit D x)
    A.trees = collect D x oracle (limit D x) ∧ A.objectives.map oracle = A.trees ∧
    A.objectives.length ≤ limit D x ∧
    (∀ c ∈ A.objectives, bits c ≤ limit D x + 1) ∧
    (∀ T ∈ A.trees, bits (normal x T) ≤ bits x + 2) ∧
    A.coordinates ≤ limit D x * (2 * (limit D x*m))
  finalLP : let A := collect D x oracle (limit D x)
    basicCalls x A ≤ 1 ∧
    basicTable m (bits x) (columns x A).card ≤ basicTable m (bits x) (limit D x)
  weights : ∀ T ∈ (compute D basic x oracle).support,
    width ((compute D basic x oracle).weight T) ≤ Basic.weightBits m (bits x)
  output : resultSize (compute D basic x oracle) ≤ resultBound m (bits x)

theorem master {D : Ellipsoid} {basic : BasicLP}
    (h : PrizeAlgorithm.Guarantee G C x D basic oracle) : Master D basic x oracle := by
  refine ⟨?_,?_,h.marginals.weight_width h.sparse,result_size h.marginals h.sparse⟩
  · obtain ⟨he,hm,hl,hb,hc⟩ := traced_spec D x oracle _ le_rfl
    exact ⟨he,hm,by rw [← List.length_map (f := oracle),hm]; exact hl,
      fun _ hc => (hb _ hc).bits_le, fun T _ => (normal_bits x T).bits_le,hc⟩
  · refine ⟨by unfold basicCalls; split <;> omega,?_⟩
    have := h.columns_bound
    unfold basicTable
    gcongr

end ThinTrees.Marginal
