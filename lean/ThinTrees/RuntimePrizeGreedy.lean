module

public import ThinTrees.RuntimeTransfer
public import ThinTrees.RuntimeValid
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log

@[expose] public section

/-! # The fallback of the prize search on a face matroid

Consider candidates in decreasing prize order. Among equal prizes use
the smallest remaining edge index. Two fixed-length masks suffice,
even if some masks in the input are empty. -/

namespace ThinTrees.Runtime.PrizeSearch
open Marginal RuntimeMarginal PrizeAlgorithm Finset TightSearch
open Turing.MultiTapeTM ComputableInPolyTime DenseLP.Binary

abbrev Masks := List Bool × List Bool
abbrev encMasks := encProd encBits encBits
abbrev RankData := List ℚ × List Bool
abbrev encRank := encProd encVec encBits

def wins (a : RankData) (i : ℕ) :=
  a.2.getD i false && (Augmentation.edges a.2).all fun j =>
    decide (a.1.getD j 0 ≤ a.1.getD i 0)

def best (a : RankData) := Transfer.first a.2.length (wins a)

def remove (s : List Bool) (i : ℕ) :=
  (List.range s.length).map fun k => decide (k ≠ i) && s.getD k false

variable (U : CostLP.IntegerCut.EK.UniformProgram)

def step (q : SignedInput) (s : Masks) : Masks :=
  let i := best (q.2,s.1)
  (remove s.1 i,Augmentation.accept (independent U) q.1 s.2 i)

def fallback (q : SignedInput) :=
  let m := q.2.length
  ((step U q)^[m] (List.replicate m true,List.replicate m false)).2

theorem wins_time : ComputableInPolyTime (fun p : RankData × ℕ => wins p.1 p.2)
    (encProd encRank encUnary) encBool := by
  have ha := fst encRank encUnary
  have hi := snd encRank encUnary
  have he := Augmentation.edges_time.comp ha.snd'
  have hq := fst (encProd encVec encRat) encUnary
  have hc := rat_le' (listGetDWithInput hq.fst' (snd _ encUnary) 0) hq.snd'
  have hall := allWith hc (ha.fst'.prod (listGetDWithInput ha.fst' hi 0)) he
  have h := bool_and' (bitsGetDWithInput ha.snd' hi false) hall
  exact h

theorem best_time : ComputableInPolyTime best encRank encUnary :=
  (headD 0 (encA := encUnary)).comp
    (filterWithInput (test := wins)
      (range.comp (length_bits.comp (snd encVec encBits))) wins_time)

theorem remove_time : ComputableInPolyTime (fun p : List Bool × ℕ => remove p.1 p.2)
    (encProd encBits encUnary) encBits := by
  have h := fst (encProd encBits encUnary) encUnary
  have hi := snd (encProd encBits encUnary) encUnary
  exact mapToBitsWithInput (f := fun p k => decide (k ≠ p.2) && p.1.getD k false)
    (range.comp (length_bits.comp (fst encBits encUnary)))
    (bool_and' (hi.decide_ne h.snd') (bitsGetDWithInput h.fst' hi false))

theorem step_time : ComputableInPolyTime (fun p : SignedInput × Masks => step U p.1 p.2)
    (encProd encSignedInput encMasks) encMasks := by
  have hq := fst encSignedInput encMasks
  have hs := snd encSignedInput encMasks
  have hi := best_time.comp (hq.snd'.prod hs.fst')
  have hp := (Augmentation.accept_time (independent_time U)).comp ((hq.fst'.prod hs.snd').prod hi)
  have h := (remove_time.comp (hs.fst'.prod hi)).prod hp
  simpa only [Function.comp_def,step] using h

theorem fallback_time : ComputableInPolyTime (fallback U) encSignedInput encBits := by
  have hn := (snd encPoint encVec).length_list'
  have hi := ((bitsReplicate true).comp hn).prod ((bitsReplicate false).comp hn)
  refine (iterateWith_of_bounded_growth (step := step U) id' hn hi (step_time U)
    (growth := fun _ => 0) (.const 0) ?_).snd'
  intro x s
  simp [step,remove,Augmentation.accept_length]

variable {n m : ℕ}

lemma best_eq (p : QVector m) (S : Label m) (hs : S.Nonempty) :
    best (List.ofFn p,maskOf S) = (bestRemaining p S hs).val := by
  unfold best bestRemaining
  simp only [mask_length]
  apply Transfer.first_eq
  intro i
  simp only [wins,mask_lookup,Augmentation.edges_mask,List.all_eq_true,List.mem_map,
    Finset.mem_sort,Bool.and_eq_true,decide_eq_true_eq,forall_exists_index,and_imp,
    forall_apply_eq_imp_iff₂,lookup,mem_filter]
  exact and_congr_right fun hi => ⟨fun h =>
    le_antisymm (le_sup' _ hi) (Finset.sup'_le hs p h),fun h j hj => h.symm ▸ le_sup' p hj⟩

lemma remove_eq (S : Label m) (i : Fin m) :
    remove (maskOf S) i.val = maskOf (S.erase i) := by
  rw [remove,mask_length,tabulate_eq]
  refine congrArg List.ofFn (funext fun j => Bool.eq_iff_iff.mpr ?_)
  simp only [Bool.and_eq_true,mask_lookup,decide_eq_true_eq,Ne,Fin.val_inj]
  simp [Finset.mem_erase]

lemma iterate_eq (q : SignedInput) (p : QVector m) (hp : q.2 = List.ofFn p)
    (k : ℕ) (S I : Label m) (hk : S.card = k) :
    ((step U q)^[k] (maskOf S,maskOf I)).2 =
      maskOf ((greedyPlan p k S I).run (fun s => independent U (q.1,maskOf s))) := by
  induction k generalizing S I with
  | zero => rfl
  | succ k ih =>
    have hs : S.Nonempty := card_pos.mp (by omega)
    let i := bestRemaining p S hs
    have hi : i ∈ S := (mem_filter.mp (min'_mem _ _)).1
    have hsk : (S.erase i).card = k := by rw [card_erase_of_mem hi,hk]; omega
    rw [Function.iterate_succ_apply,greedyPlan,dite_eq_left hs]
    simp only [step,hp,best_eq p S hs,remove_eq,Augmentation.accept,
      Augmentation.proposal_mask,MoveSearch.Plan.run]
    split <;> exact ih _ _ hsk

theorem fallback_eq (G : Graph n m) (z p : QVector m) :
    fallback U (point G z,List.ofFn p) =
      maskOf ((greedyPlan p m univ ∅).run fun s => independent U (point G z,maskOf s)) := by
  have h := iterate_eq U (point G z,List.ofFn p) p rfl m univ ∅ (by simp)
  simpa [fallback,show maskOf (univ : Label m) = List.replicate m true by simp [maskOf],
    show maskOf (∅ : Label m) = List.replicate m false by simp [maskOf]] using h

end ThinTrees.Runtime.PrizeSearch
