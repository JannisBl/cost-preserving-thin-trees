module

public import ThinTrees.RuntimeProduct
public import ThinTrees.RuntimeForest

@[expose] public section

/-! # The face-product independence oracle on binary inputs

Send the proposed set to each quotient via its inherited edge mask.
At each leaf the restricted set must avoid all forbidden labels and
pass the edge-deletion forest test.
-/

namespace ThinTrees.Runtime.TightSearch
open Turing.MultiTapeTM ComputableInPolyTime
open CostLP CostLP.IntegerCut.EK Marginal Finset

def accepts (s : List Bool) (l : Leaf) :=
  let i := s.zipWith (· && ·) l.2.1
  decide (pop (i.zipWith (· && ·) l.2.2) = 0) && Runtime.Forest.check (l.1,i)

def test (z : List Leaf × List Bool) := z.1.all (accepts z.2)

variable (U : UniformProgram)

def independent (p : Point × List Bool) := test (factors U p.1,p.2)

theorem accepts_time : ComputableInPolyTime (fun p : List Bool × Leaf => accepts p.1 p.2)
    (encProd encBits encLeaf) encBool := by
  have hl := snd encBits encLeaf
  have hi := bitsZipWithInput (· && ·) (fst encBits encLeaf) hl.snd'.fst'
  have hd := pop_time.comp (bitsZipWithInput (· && ·) hi hl.snd'.snd')
  exact bool_and' (hd.decide_eq' (const 0)) (Runtime.Forest.check_time.comp (hl.fst'.prod hi))

theorem test_time : ComputableInPolyTime test (encProd encLeaves encBits) encBool :=
  allWith accepts_time (snd encLeaves encBits) (fst encLeaves encBits)

theorem independent_time :
    ComputableInPolyTime (independent U) (encProd encPoint encBits) encBool := by
  unfold independent
  have h := test_time.comp (((factors_time U).comp (fst encPoint encBits)).prod (snd encPoint encBits))
  simpa only [Function.comp_def] using h

variable {m n : ℕ}

lemma test_leaves (P : Formulation m) (A I : Label m) (h : P.maxOrder ≤ m+1) :
    test (leaves P A,maskOf I) = P.test A (I ∩ A) := by
  induction P generalizing A with
  | leaf n G Z =>
    change n ≤ m+1 at h
    simp only [test,leaves,List.all_cons,List.all_nil,Bool.and_true,accepts,mask_and,pop_mask,
      Runtime.Forest.check_eq G _ h,Formulation.test,inter_subset_right,true_and,card_eq_zero,
      disjoint_iff_inter_eq_empty]
  | split D L R hl hr =>
    rw [Formulation.maxOrder,max_le_iff] at h
    simp only [test,leaves,List.all_append,Formulation.test]
    rw [inter_assoc,inter_assoc]
    exact congrArg₂ Bool.and (hl (A ∩ D) h.1) (hr (A ∩ Dᶜ) h.2)

theorem independent_eq (G : Graph n m) (x : QVector m)
    (hn : 0 < n) (hx : real x ∈ G.poly) (I : Label m) :
    independent U (point G x, maskOf I) = ((oracle m).build n G x).1.test univ I := by
  have ho := ((oracle m).size_rec n hx hn le_rfl le_rfl).2.2
  rw [independent,factors_eq U G x hn hx,test_leaves _ _ _ (ho.trans (order_bound hx)),inter_univ]

theorem independent_iff (G : Graph n m) (x : QVector m)
    (hn : 0 < n) (hx : real x ∈ G.poly) (I : Label m) :
    independent U (point G x, maskOf I) = true ↔ I ∈ independentSets (G.faceBases (real x)) := by
  rw [independent_eq U G x hn hx]
  exact (built (oracle m) hn hx le_rfl).formulation.independence hn hx I

theorem independence_oracle :
    RunsInPolyTime (encProd encPoint encBits) encBool (independent U) ∧
    ∀ {n m : ℕ} (G : Graph n m) (x : QVector m), 0 < n → real x ∈ G.poly →
      ∀ I : Label m, independent U (point G x,maskOf I) = true ↔
        I ∈ independentSets (G.faceBases (real x)) :=
  ⟨runs_iff.mpr (independent_time U),fun G x hn hx => independent_iff U G x hn hx⟩

end ThinTrees.Runtime.TightSearch
