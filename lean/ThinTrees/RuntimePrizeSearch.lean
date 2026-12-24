module

public import ThinTrees.RuntimePrizeGrid
public import ThinTrees.RuntimePrizeGreedy
public import ThinTrees.RuntimePrizeLevels

@[expose] public section

/-! # Polynomial-time search over the dyadic guesses

For the cost reduction the accuracy is 1/2 and the oracle is that of
the minimal face. Compute one common tree, try the guesses in order,
and take the first passing answer or the greedy fallback. Evaluating
all guesses eagerly gives exactly the short-circuit search result. -/

namespace ThinTrees.Runtime.PrizeSearch
open Marginal RuntimeMarginal PrizeAlgorithm Finset TightSearch
open Turing.MultiTapeTM ComputableInPolyTime DenseLP.Binary
open PrizeLevels (Increment Input encInput encCall levels levels_time levels_eq Agrees)

variable {Cf : ℝ} {Λ : ℕ} (U : CostLP.IntegerCut.EK.UniformProgram)
  (D : Reduction.Components Cf Λ) (f : Reduction.Face) (inc : Increment)

def trial (x : Input) :=
  let q := x.1
  if total q = 0 then List.replicate q.2.length false
  else if (Augmentation.edges (heavyMask q)).length = 0 then levels inc (x,heightOf q,initial q)
  else singletonOf (heavyMask q)

def attempts (q : SignedInput) (is : List ℕ) :=
  is.map fun i => trial inc (q,f q.1,i)

def choose (q : SignedInput) (xs : List (List Bool)) :=
  ((xs.filter (pass q)) ++ [fallback U q]).headD []

def run (q : SignedInput) :=
  choose U q (attempts f inc q (List.range (Nat.clog 2 q.2.length + 1)))

theorem trial_time (hi : ComputableInPolyTime inc encCall encBits) :
    ComputableInPolyTime (trial inc) encInput encBits := by
  have h := fst encSignedInput (encProd encBits encUnary)
  have hH := heavy_time.comp h
  have hl := (levels_time hi).comp (id'.prod ((height_time.comp h).prod (initial_time.comp h)))
  exact ite_decide (rat_eq' (total_time.comp h) (const 0))
    ((bitsReplicate false).comp h.snd'.length_list')
    (ite_decide ((Augmentation.edges_time.comp hH).length_list'.decide_eq' (const 0))
      hl (singleton_time.comp hH))

theorem run_time (hf : RunsInPolyTime encPoint encBits f)
    (hi : ComputableInPolyTime inc encCall encBits) :
    RunsInPolyTime encSignedInput encBits (run U f inc) := by
  have hq := fst encSignedInput encUnary
  have hn := unary_succ.comp ((unary_clog_const 2).comp (snd encPoint encVec).length_list')
  have ht := (trial_time inc hi).comp (hq.prod (((runs_iff.mp hf).comp hq.fst').prod
    (snd encSignedInput encUnary)))
  have ha := mapWithInput (f := fun q i => trial inc (q,f q.1,i)) (range.comp hn) ht
  have hw := filterWithInput (test := pass) ha pass_time
  have hr := cons' (fallback_time U) (const [])
  exact runs_iff.mpr ((headD [] (encA := encBits)).comp (listAppend' hw hr))

def Implements : Prop :=
  ∀ {n m : ℕ} (G : Graph (n+1) m) (z p : QVector m), real z ∈ G.poly → (∀ e, 0 ≤ p e) →
    ∀ i : ℕ, i ≤ Nat.clog 2 m → Agrees U D inc G z p ((D.tree n m G).run z) i

variable {n m : ℕ} {G : Graph (n+1) m} {z p : QVector m}

theorem trial_eq {T : Label m} {i : ℕ} (h : Agrees U D inc G z p T i) :
    trial inc ((point G z,List.ofFn p),maskOf T,i) =
      maskOf (((D.half m).trial G (walk G T) p z (1/2) (2^i)).run
        (fun S => independent U (point G z,maskOf S))) := by
  simp only [trial,total_eq,List.length_ofFn,heavy_eq,Augmentation.edges_mask,
    List.length_map,Finset.length_sort,height_eq,initial_eq,Half.trial]
  by_cases hz : value p z = 0
  · simp [hz,MoveSearch.Plan.run,maskOf]
  rw [ite_eq_right hz,ite_eq_right hz]
  by_cases hh : (large p z).Nonempty
  · rw [ite_eq_right (ne_of_gt (card_pos.mpr hh)),dite_eq_left hh,singleton_eq _ hh]
    rfl
  rw [dite_eq_right hh,ite_eq_left (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hh))]
  exact levels_eq h _ _

theorem agreement (hf : Reduction.FaceAgreement D f) (hi : Implements U D inc) :
    Reduction.PrizeAgreement D U (run U f inc) := by
  intro n m G z p hz hp
  let q : SignedInput := (point G z,List.ofFn p)
  let T := (D.tree n m G).run z
  let tests := fun i : ℕ => (D.half m).trial G (walk G T) p z (1/2) (2^i)
  let oracle := fun I : Label m => independent U (point G z,maskOf I)
  let back := greedyPlan p m univ ∅
  have ht : f q.1 = maskOf T := (hf G z hz).trans
    (Reduction.unpack_eq (fun n m G z _ => (D.tree n m G).run z) G z z)
  have aux (i k : ℕ) (hk : i+k ≤ Nat.clog 2 m + 1) :
      choose U q (attempts f inc q (List.range' i k)) =
        maskOf ((search tests (accepts p z (1/2)) back i k).run oracle) := by
    induction k generalizing i with
    | zero =>
      simp only [attempts,choose,List.range'_zero,List.map_nil,List.filter_nil,List.nil_append,
        List.headD_cons,search]
      exact fallback_eq U G z p
    | succ k ih =>
      have he : trial inc (q,f q.1,i) = maskOf ((tests i).run oracle) := by
        rw [ht]
        exact trial_eq U D inc (hi G z p hz hp i (by omega))
      rw [search,MoveSearch.Plan.run_bind,List.range'_succ]
      have hpq (s : Label m) : pass q (maskOf s) = accepts p z (1/2) s := pass_eq G z p s
      simp only [attempts,List.map_cons,he,choose,List.filter_cons,hpq]
      split
      · rfl
      exact ih (i+1) (by omega)
  unfold Reduction.Components.prize
  rw [Reduction.unpack_eq,Half.solve,run,List.length_ofFn,List.range_eq_range']
  exact aux 0 _ (by omega)

end ThinTrees.Runtime.PrizeSearch
