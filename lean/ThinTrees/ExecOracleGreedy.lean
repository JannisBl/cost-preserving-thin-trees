module

public import ThinTrees.ExecOracleLoop
public import ThinTrees.RuntimePrizeGreedy

@[expose] public section

/-! # Greedy augmentation and the prize fallback with a Boolean independence oracle -/

namespace ThinTrees.ExecOracle
open ThinTrees.Runtime Runtime.PrizeSearch Marginal RuntimeMarginal PrizeAlgorithm Finset
open Turing.MultiTapeTM ComputableInPolyTime DenseLP.Binary

theorem accept_time :
    Relative (fun o (p : (Point × Word) × ℕ) =>
      Augmentation.accept (fun q => o q.2) p.1.1 p.1.2 p.2)
      (encProd (encProd encPoint encBits) encUnary) encBits := by
  have hx := fst (encProd encPoint encBits) encUnary
  have hj := Augmentation.proposal_time.comp (hx.snd'.prod (snd _ _))
  have h := (Relative.gate.pre hj).prod (Relative.pure (hj.prod hx.snd'))
  have hs := snd encBool (encProd encBits encBits)
  exact h.post ((fst _ _).ite hs.fst' hs.snd')

def greedyStep (o : Test) (q : SignedInput) (s : Masks) : Masks :=
  let i := best (q.2,s.1)
  (remove s.1 i,Augmentation.accept (fun r => o r.2) q.1 s.2 i)

def fallback (o : Test) (q : SignedInput) :=
  let m := q.2.length
  ((greedyStep o q)^[m] (List.replicate m true,List.replicate m false)).2

theorem greedyStep_time : Relative (fun o (p : SignedInput × Masks) =>
    greedyStep o p.1 p.2) (encProd encSignedInput encMasks) encMasks := by
  have hq := fst encSignedInput encMasks
  have hs := snd encSignedInput encMasks
  have hi := best_time.comp (hq.snd'.prod hs.fst')
  have hp := accept_time.pre ((hq.fst'.prod hs.snd').prod hi)
  exact (Relative.pure (remove_time.comp (hs.fst'.prod hi))).prod hp

theorem fallback_time : Relative fallback encSignedInput encBits := by
  have hn := (snd encPoint encVec).length_list'
  have hi := ((bitsReplicate true).comp hn).prod ((bitsReplicate false).comp hn)
  refine (Relative.nonincreasing (step := greedyStep) hn hi greedyStep_time ?_).snd'
  intro o x s
  simp [greedyStep,remove,Augmentation.accept_length]

variable {m : ℕ}

lemma greedy_iterate_eq (o : Test) (q : SignedInput) (p : QVector m) (hp : q.2 = List.ofFn p)
    (k : ℕ) (S I : Label m) (hk : S.card = k) :
    ((greedyStep o q)^[k] (maskOf S,maskOf I)).2 =
      maskOf ((greedyPlan p k S I).run (fun s => o (maskOf s))) := by
  induction k generalizing S I with
  | zero => rfl
  | succ k ih =>
    have hs : S.Nonempty := card_pos.mp (by omega)
    let i := bestRemaining p S hs
    have hi : i ∈ S := (mem_filter.mp (min'_mem _ _)).1
    have hsk : (S.erase i).card = k := by rw [card_erase_of_mem hi,hk]; omega
    rw [Function.iterate_succ_apply,greedyPlan,dite_eq_left hs]
    simp only [greedyStep,hp,best_eq p S hs,remove_eq,Augmentation.accept,
      Augmentation.proposal_mask,MoveSearch.Plan.run]
    split <;> exact ih _ _ hsk

theorem fallback_eq (o : Test) (pt : Point) (p : QVector m) :
    fallback o (pt,List.ofFn p) =
      maskOf ((greedyPlan p m univ ∅).run fun s => o (maskOf s)) := by
  have h := greedy_iterate_eq o (pt,List.ofFn p) p rfl m univ ∅ (by simp)
  simpa [fallback,show maskOf (univ : Label m) = List.replicate m true by simp [maskOf],
    show maskOf (∅ : Label m) = List.replicate m false by simp [maskOf]] using h

end ThinTrees.ExecOracle
